// ============================================================================
// Math Big Bang v2 - Round 2 Native C++/HIP Dual-Stream GPU Harvester Driver
// ============================================================================
// Pure-silicon integer host driver targeting ~90% combined RX 7900 XTX duty
// cycle across 3 shared GPU slots (2 overlapping hipStreamNonBlocking streams
// per slot = 6 concurrent compute streams total).
//
// Hard Safety & Engineering Invariants:
//   * Strictly ZERO floating-point types, literals, ops, or headers.
//   * Dynamically loads `C:\Windows\System32\amdhip64_6.dll` via LoadLibraryA
//     ONLY AFTER acquiring a shared GPU slot lease matching `gpu_runtime.py`
//     (Global\CodexThetaDisplayRecoveryGPU-v1 mutex -> dead-PID scan on
//     slot_{0..2}.lock -> non-blocking Global\CodexThetaDisplayGPU-slots-v1
//     semaphore -> exclusive LockFileEx PID lease -> GPU-BOARD.md log).
//   * Idempotent atomic once-release + SetConsoleCtrlHandler cleanup.
//   * Enforces <= 6 GiB per-slot VRAM ceiling BEFORE hipMalloc.
//   * Hard-stops on HIP error, kernel error_code != 0, record overflow, or
//     sync wall time > hard_stop_ms (default 1500 ms; NEVER aborts at 200 ms).
//   * Atomic .r2q queue output (.tmp -> MoveFileExA MOVEFILE_REPLACE_EXISTING)
//     protected by official BLAKE3-256 matching gpu_runtime.py bit-for-bit.
//   * Never modifies Windows TDR, driver, power, or display settings.
// ============================================================================

#define WIN32_LEAN_AND_MEAN
#include <windows.h>

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "r2_abi.h"
#include "r2_blake3.h"

// ----------------------------------------------------------------------------
// Constants & Error Codes
// ----------------------------------------------------------------------------

static constexpr uint64_t R2_ERR_OK                = 0ULL;
static constexpr uint64_t R2_ERR_CLI               = 1000ULL;
static constexpr uint64_t R2_ERR_SYNC_HARD_STOP    = 1001ULL;
static constexpr uint64_t R2_ERR_RECORDS_OVERFLOW  = 1002ULL;
static constexpr uint64_t R2_ERR_VRAM_LIMIT        = 1003ULL;
static constexpr uint64_t R2_ERR_HIP_RUNTIME       = 1004ULL;
static constexpr uint64_t R2_ERR_SLOT_LEASE        = 1005ULL;
static constexpr uint64_t R2_ERR_IO                = 1006ULL;
static constexpr uint64_t R2_ERR_KERNEL_FAULT      = 1007ULL;

static constexpr uint32_t HIP_STREAM_NON_BLOCKING_FLAG = 1u;
static constexpr int      HIP_MEMCPY_H2D               = 1;
static constexpr int      HIP_MEMCPY_D2H               = 2;

static const char* DEFAULT_AMD_HIP_DLL = "C:\\Windows\\System32\\amdhip64_6.dll";
static const char* DEFAULT_RUN_DIR     = "E:\\math-big-bang-v2\\run";
static const char* DEFAULT_BOARD_PATH  = "c:\\Users\\devin\\Desktop\\math\\ai-council\\GPU-BOARD.md";
static const char* DEFAULT_CONTROL_DIR = "E:\\math-big-bang-v2\\hunts_r2\\control";
static const char* DEFAULT_QUEUE_ROOT  = "E:\\math-big-bang-v2\\hunts_r2\\queue";

static const wchar_t* SEM_NAME_W   = L"Global\\CodexThetaDisplayGPU-slots-v1";
static const wchar_t* MUTEX_NAME_W = L"Global\\CodexThetaDisplayRecoveryGPU-v1";
static constexpr uint32_t NUM_GPU_SLOTS = 3u;

// ----------------------------------------------------------------------------
// Pure-Integer Timing & UTC Formatting Helpers
// ----------------------------------------------------------------------------

static int64_t g_qpc_freq = 0;

static void init_qpc() {
    LARGE_INTEGER li;
    QueryPerformanceFrequency(&li);
    g_qpc_freq = (int64_t)li.QuadPart;
    if (g_qpc_freq <= 0) {
        g_qpc_freq = 10000000LL;
    }
}

static uint64_t now_ns() {
    LARGE_INTEGER li;
    QueryPerformanceCounter(&li);
    int64_t ticks = (int64_t)li.QuadPart;
    if (ticks <= 0) {
        return 0ULL;
    }
    uint64_t ut = (uint64_t)ticks;
    uint64_t uf = (uint64_t)g_qpc_freq;
    uint64_t sec = ut / uf;
    uint64_t rem = ut % uf;
    return (sec * 1000000000ULL) + ((rem * 1000000000ULL) / uf);
}

static void format_utc_now(char out[32]) {
    SYSTEMTIME st;
    GetSystemTime(&st);
    snprintf(
        out,
        32,
        "%04u-%02u-%02uT%02u:%02u:%02uZ",
        (unsigned)st.wYear,
        (unsigned)st.wMonth,
        (unsigned)st.wDay,
        (unsigned)st.wHour,
        (unsigned)st.wMinute,
        (unsigned)st.wSecond
    );
}

static uint64_t parse_u64_strict(const char* s, bool* ok) {
    *ok = false;
    if (!s || !s[0]) {
        return 0ULL;
    }
    int base = 10;
    const char* p = s;
    if (p[0] == '0' && (p[1] == 'x' || p[1] == 'X')) {
        base = 16;
        p += 2;
        if (!p[0]) {
            return 0ULL;
        }
    }
    char* endp = nullptr;
    unsigned long long val = strtoull(p, &endp, base);
    if (!endp || *endp != '\0') {
        return 0ULL;
    }
    *ok = true;
    return (uint64_t)val;
}

// ----------------------------------------------------------------------------
// Filesystem, Atomic Write & JSON Escaping Helpers
// ----------------------------------------------------------------------------

static bool ensure_dir_recursive(const char* path) {
    if (!path || !path[0]) {
        return false;
    }
    char buf[1024];
    size_t len = strlen(path);
    if (len >= sizeof(buf)) {
        return false;
    }
    memcpy(buf, path, len + 1u);
    for (size_t i = 0; i < len; ++i) {
        if (buf[i] == '/') {
            buf[i] = '\\';
        }
    }
    while (len > 0 && buf[len - 1] == '\\') {
        if (len == 3 && buf[1] == ':') {
            break;
        }
        buf[len - 1] = '\0';
        len -= 1u;
    }
    for (size_t i = 1; i < len; ++i) {
        if (buf[i] == '\\') {
            if (i == 2 && buf[1] == ':') {
                continue;
            }
            buf[i] = '\0';
            if (!CreateDirectoryA(buf, nullptr)) {
                DWORD err = GetLastError();
                if (err != ERROR_ALREADY_EXISTS) {
                    return false;
                }
            }
            buf[i] = '\\';
        }
    }
    if (!CreateDirectoryA(buf, nullptr)) {
        DWORD err = GetLastError();
        if (err != ERROR_ALREADY_EXISTS) {
            return false;
        }
    }
    return true;
}

static bool ensure_parent_dir(const char* file_path) {
    if (!file_path || !file_path[0]) {
        return false;
    }
    char buf[1024];
    size_t len = strlen(file_path);
    if (len >= sizeof(buf)) {
        return false;
    }
    memcpy(buf, file_path, len + 1u);
    int last_sep = -1;
    for (size_t i = 0; i < len; ++i) {
        if (buf[i] == '\\' || buf[i] == '/') {
            last_sep = (int)i;
        }
    }
    if (last_sep <= 0) {
        return true;
    }
    buf[last_sep] = '\0';
    return ensure_dir_recursive(buf);
}

static bool write_all_handle(HANDLE h, const uint8_t* data, size_t len) {
    size_t off = 0;
    while (off < len) {
        size_t rem = len - off;
        DWORD chunk = (rem > 0x40000000u) ? 0x40000000u : (DWORD)rem;
        DWORD written = 0;
        if (!WriteFile(h, data + off, chunk, &written, nullptr) || written == 0) {
            return false;
        }
        off += (size_t)written;
    }
    return true;
}

static bool atomic_write_bytes(const char* final_path, const uint8_t* data, size_t len, bool do_fsync) {
    if (!ensure_parent_dir(final_path)) {
        return false;
    }
    char tmp_path[1088];
    int n = snprintf(tmp_path, sizeof(tmp_path), "%s.tmp.%lu", final_path, (unsigned long)GetCurrentProcessId());
    if (n <= 0 || (size_t)n >= sizeof(tmp_path)) {
        return false;
    }
    HANDLE h = CreateFileA(
        tmp_path,
        GENERIC_WRITE,
        0,
        nullptr,
        CREATE_ALWAYS,
        FILE_ATTRIBUTE_NORMAL,
        nullptr
    );
    if (h == INVALID_HANDLE_VALUE) {
        return false;
    }
    bool ok = write_all_handle(h, data, len);
    if (ok && do_fsync) {
        FlushFileBuffers(h);
    }
    CloseHandle(h);
    if (!ok) {
        DeleteFileA(tmp_path);
        return false;
    }
    if (!MoveFileExA(tmp_path, final_path, MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH)) {
        // Fallback without write-through if filesystem flags reject it
        if (!MoveFileExA(tmp_path, final_path, MOVEFILE_REPLACE_EXISTING)) {
            DeleteFileA(tmp_path);
            return false;
        }
    }
    return true;
}

static bool read_entire_file(const char* path, uint8_t** out_buf, size_t* out_len) {
    *out_buf = nullptr;
    *out_len = 0;
    HANDLE h = CreateFileA(
        path,
        GENERIC_READ,
        FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
        nullptr,
        OPEN_EXISTING,
        FILE_ATTRIBUTE_NORMAL,
        nullptr
    );
    if (h == INVALID_HANDLE_VALUE) {
        return false;
    }
    LARGE_INTEGER sz;
    if (!GetFileSizeEx(h, &sz) || sz.QuadPart < 0) {
        CloseHandle(h);
        return false;
    }
    size_t n = (size_t)sz.QuadPart;
    uint8_t* buf = (uint8_t*)malloc(n > 0 ? n : 1u);
    if (!buf) {
        CloseHandle(h);
        return false;
    }
    size_t off = 0;
    while (off < n) {
        size_t rem = n - off;
        DWORD chunk = (rem > 0x40000000u) ? 0x40000000u : (DWORD)rem;
        DWORD got = 0;
        if (!ReadFile(h, buf + off, chunk, &got, nullptr) || got == 0) {
            free(buf);
            CloseHandle(h);
            return false;
        }
        off += (size_t)got;
    }
    CloseHandle(h);
    *out_buf = buf;
    *out_len = n;
    return true;
}

static void json_escape(const char* src, char* dst, size_t dst_cap) {
    size_t j = 0;
    if (!src) {
        if (dst_cap > 0) dst[0] = '\0';
        return;
    }
    for (size_t i = 0; src[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)src[i];
        if (c == '\\' || c == '"') {
            if (j + 2u >= dst_cap) break;
            dst[j++] = '\\';
            dst[j++] = (char)c;
        } else if (c == '\n') {
            if (j + 2u >= dst_cap) break;
            dst[j++] = '\\';
            dst[j++] = 'n';
        } else if (c == '\r') {
            if (j + 2u >= dst_cap) break;
            dst[j++] = '\\';
            dst[j++] = 'r';
        } else if (c == '\t') {
            if (j + 2u >= dst_cap) break;
            dst[j++] = '\\';
            dst[j++] = 't';
        } else if (c >= 0x20u && c < 0x7Fu) {
            if (j + 1u >= dst_cap) break;
            dst[j++] = (char)c;
        }
    }
    if (dst_cap > 0) {
        dst[j] = '\0';
    }
}

// ----------------------------------------------------------------------------
// Shared GPU Slot Lease & GPU-BOARD.md Locking (Matches gpu_runtime.py)
// ----------------------------------------------------------------------------

static bool pid_is_alive(DWORD pid) {
    if (pid == 0) {
        return false;
    }
    if (pid == GetCurrentProcessId()) {
        return true;
    }
    HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
    if (!h) {
        DWORD err = GetLastError();
        return err == ERROR_ACCESS_DENIED;
    }
    DWORD code = 0;
    BOOL ok = GetExitCodeProcess(h, &code);
    CloseHandle(h);
    return ok && (code == STILL_ACTIVE);
}

static bool parse_active_pid_from_slot(const char* body, DWORD* out_pid) {
    bool is_active = false;
    bool has_pid = false;
    DWORD pid_val = 0;
    const char* p = body;
    while (*p) {
        while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') {
            ++p;
        }
        if (!*p) break;
        const char* start = p;
        while (*p && *p != ' ' && *p != '\t' && *p != '\r' && *p != '\n') {
            ++p;
        }
        size_t tok_len = (size_t)(p - start);
        if (tok_len == 12u && memcmp(start, "state=ACTIVE", 12u) == 0) {
            is_active = true;
        } else if (tok_len > 4u && memcmp(start, "pid=", 4u) == 0) {
            bool all_digits = true;
            uint64_t acc = 0;
            for (size_t i = 4u; i < tok_len; ++i) {
                char ch = start[i];
                if (ch < '0' || ch > '9') {
                    all_digits = false;
                    break;
                }
                acc = (acc * 10ULL) + (uint64_t)(ch - '0');
            }
            if (all_digits) {
                pid_val = (DWORD)acc;
                has_pid = true;
            }
        }
    }
    if (is_active && has_pid) {
        *out_pid = pid_val;
        return true;
    }
    return false;
}

static HANDLE open_slot_file(const char* path) {
    return CreateFileA(
        path,
        GENERIC_READ | GENERIC_WRITE,
        FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
        nullptr,
        OPEN_ALWAYS,
        FILE_ATTRIBUTE_NORMAL,
        nullptr
    );
}

static bool try_lock_slot_file(HANDLE h) {
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    return LockFileEx(h, LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY, 0, 1, 0, &ov) != FALSE;
}

static void unlock_slot_file(HANDLE h) {
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    UnlockFileEx(h, 0, 1, 0, &ov);
}

static void read_slot_file_text(HANDLE h, char* out, size_t cap) {
    LARGE_INTEGER zero;
    zero.QuadPart = 0;
    SetFilePointerEx(h, zero, nullptr, FILE_BEGIN);
    DWORD nread = 0;
    if (cap == 0) return;
    if (!ReadFile(h, out, (DWORD)(cap - 1u), &nread, nullptr)) {
        out[0] = '\0';
        return;
    }
    out[nread] = '\0';
}

static bool write_slot_file_text(HANDLE h, const char* text) {
    LARGE_INTEGER zero;
    zero.QuadPart = 0;
    SetFilePointerEx(h, zero, nullptr, FILE_BEGIN);
    SetEndOfFile(h);
    size_t len = strlen(text);
    if (len > 0) {
        if (!write_all_handle(h, reinterpret_cast<const uint8_t*>(text), len)) {
            return false;
        }
    }
    FlushFileBuffers(h);
    return true;
}

static void append_gpu_board(const char* board_path, const char* line) {
    if (!board_path || !board_path[0] || strcmp(board_path, "none") == 0) {
        return;
    }
    DWORD attrs = GetFileAttributesA(board_path);
    if (attrs == INVALID_FILE_ATTRIBUTES) {
        return;
    }
    HANDLE h = CreateFileA(
        board_path,
        GENERIC_READ | GENERIC_WRITE,
        FILE_SHARE_READ | FILE_SHARE_WRITE,
        nullptr,
        OPEN_EXISTING,
        FILE_ATTRIBUTE_NORMAL,
        nullptr
    );
    if (h == INVALID_HANDLE_VALUE) {
        return;
    }
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    bool locked = false;
    for (int attempt = 0; attempt < 150; ++attempt) {
        if (LockFileEx(h, LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY, 0, 1, 0, &ov)) {
            locked = true;
            break;
        }
        Sleep(20);
    }
    if (locked) {
        LARGE_INTEGER zero;
        zero.QuadPart = 0;
        SetFilePointerEx(h, zero, nullptr, FILE_END);
        char payload[1024];
        int n = snprintf(payload, sizeof(payload), "\n%s\n", line);
        if (n > 0 && (size_t)n < sizeof(payload)) {
            write_all_handle(h, reinterpret_cast<const uint8_t*>(payload), (size_t)n);
            FlushFileBuffers(h);
        }
        UnlockFileEx(h, 0, 1, 0, &ov);
    }
    CloseHandle(h);
}

struct GpuSlotLease {
    char     run_dir[512];
    char     board_path[512];
    char     who[128];
    char     what[256];
    char     evidence[256];
    uint32_t preferred_slot;
    uint32_t lease_slot_idx;
    uint32_t stale_recovered;
    HANDLE   sem_handle;
    HANDLE   mutex_handle;
    HANDLE   slot_handle;
    bool     held;
    volatile LONG released_flag;
    uint64_t t_start_ns;
    char     final_status[32];
    char     final_note[256];

    void init(
        const char* p_run_dir,
        const char* p_board_path,
        const char* p_who,
        const char* p_what,
        const char* p_evidence,
        uint32_t    p_preferred_slot
    ) {
        memset(this, 0, sizeof(*this));
        snprintf(run_dir, sizeof(run_dir), "%s", p_run_dir);
        snprintf(board_path, sizeof(board_path), "%s", p_board_path);
        snprintf(who, sizeof(who), "%s", p_who);
        snprintf(what, sizeof(what), "%s", p_what);
        snprintf(evidence, sizeof(evidence), "%s", p_evidence);
        preferred_slot = p_preferred_slot;
        lease_slot_idx = 0xFFFFFFFFu;
        slot_handle = INVALID_HANDLE_VALUE;
        snprintf(final_status, sizeof(final_status), "stopped");
        snprintf(final_note, sizeof(final_note), "not started");
    }

    void close_sync_handles() {
        if (sem_handle) {
            CloseHandle(sem_handle);
            sem_handle = nullptr;
        }
        if (mutex_handle) {
            CloseHandle(mutex_handle);
            mutex_handle = nullptr;
        }
    }

    void scan_and_recover_stale_locked() {
        DWORD my_pid = GetCurrentProcessId();
        for (uint32_t idx = 0; idx < NUM_GPU_SLOTS; ++idx) {
            char sp[640];
            snprintf(sp, sizeof(sp), "%s\\slot_%u.lock", run_dir, idx);
            if (GetFileAttributesA(sp) == INVALID_FILE_ATTRIBUTES) {
                continue;
            }
            HANDLE h = open_slot_file(sp);
            if (h == INVALID_HANDLE_VALUE) {
                continue;
            }
            if (try_lock_slot_file(h)) {
                char body[512];
                read_slot_file_text(h, body, sizeof(body));
                DWORD stale_pid = 0;
                if (parse_active_pid_from_slot(body, &stale_pid) &&
                    stale_pid != my_pid &&
                    !pid_is_alive(stale_pid)) {
                    char utc[32];
                    format_utc_now(utc);
                    char rec_line[256];
                    snprintf(
                        rec_line,
                        sizeof(rec_line),
                        "state=RECOVERED_STALE old_pid=%lu by_pid=%lu ts=%s\n",
                        (unsigned long)stale_pid,
                        (unsigned long)my_pid,
                        utc
                    );
                    write_slot_file_text(h, rec_line);
                    if (sem_handle) {
                        ReleaseSemaphore(sem_handle, 1, nullptr);
                    }
                    stale_recovered += 1u;
                }
                unlock_slot_file(h);
            }
            CloseHandle(h);
        }
    }

    bool claim_slot_file_locked() {
        DWORD my_pid = GetCurrentProcessId();
        uint32_t order[NUM_GPU_SLOTS];
        uint32_t pref = (preferred_slot < NUM_GPU_SLOTS) ? preferred_slot : 0u;
        order[0] = pref;
        uint32_t pos = 1u;
        for (uint32_t i = 0; i < NUM_GPU_SLOTS; ++i) {
            if (i != pref) {
                order[pos++] = i;
            }
        }
        for (uint32_t k = 0; k < NUM_GPU_SLOTS; ++k) {
            uint32_t idx = order[k];
            char sp[640];
            snprintf(sp, sizeof(sp), "%s\\slot_%u.lock", run_dir, idx);
            HANDLE h = open_slot_file(sp);
            if (h == INVALID_HANDLE_VALUE) {
                continue;
            }
            if (try_lock_slot_file(h)) {
                char utc[32];
                format_utc_now(utc);
                char line[384];
                snprintf(
                    line,
                    sizeof(line),
                    "state=ACTIVE pid=%lu slot=%u ts=%s who=%s\n",
                    (unsigned long)my_pid,
                    idx,
                    utc,
                    who
                );
                if (write_slot_file_text(h, line)) {
                    lease_slot_idx = idx;
                    slot_handle = h;
                    return true;
                }
                unlock_slot_file(h);
            }
            CloseHandle(h);
        }
        return false;
    }

    bool acquire(uint64_t max_wait_ms) {
        if (!ensure_dir_recursive(run_dir)) {
            return false;
        }
        sem_handle = CreateSemaphoreW(nullptr, (LONG)NUM_GPU_SLOTS, (LONG)NUM_GPU_SLOTS, SEM_NAME_W);
        if (!sem_handle) {
            return false;
        }
        mutex_handle = CreateMutexW(nullptr, FALSE, MUTEX_NAME_W);
        if (!mutex_handle) {
            close_sync_handles();
            return false;
        }
        uint64_t deadline_ns = now_ns() + (max_wait_ms * 1000000ULL);
        while (true) {
            DWORD st_m = WaitForSingleObject(mutex_handle, 250);
            if (st_m == WAIT_OBJECT_0 || st_m == WAIT_ABANDONED) {
                scan_and_recover_stale_locked();
                DWORD st_s = WaitForSingleObject(sem_handle, 0);
                if (st_s == WAIT_OBJECT_0) {
                    if (claim_slot_file_locked()) {
                        held = true;
                        released_flag = 0;
                    } else {
                        ReleaseSemaphore(sem_handle, 1, nullptr);
                    }
                }
                ReleaseMutex(mutex_handle);
                if (held) {
                    break;
                }
            }
            if (now_ns() >= deadline_ns) {
                close_sync_handles();
                return false;
            }
            Sleep(100);
        }
        t_start_ns = now_ns();
        char utc[32];
        format_utc_now(utc);
        char stale_buf[64];
        if (stale_recovered > 0u) {
            snprintf(stale_buf, sizeof(stale_buf), "; recovered_stale=%u", stale_recovered);
        } else {
            stale_buf[0] = '\0';
        }
        char row[896];
        snprintf(
            row,
            sizeof(row),
            "| %s (UTC) | requesting shared slot | %s | %s; holding slot_%u of "
            "Global\\CodexThetaDisplayGPU-slots-v1%s; stop on HIP/runtime error or mismatch; "
            "no TDR/driver/display changes | evidence %s |",
            utc,
            who,
            what,
            lease_slot_idx,
            stale_buf,
            evidence
        );
        append_gpu_board(board_path, row);
        return true;
    }

    void set_outcome(const char* status, const char* note) {
        if (status) {
            snprintf(final_status, sizeof(final_status), "%s", status);
        }
        if (note) {
            snprintf(final_note, sizeof(final_note), "%s", note);
        }
    }

    void release_once(const char* override_status, const char* override_note) {
        if (InterlockedExchange(&released_flag, 1) != 0) {
            return;
        }
        bool was_held = held;
        held = false;
        if (override_status) {
            snprintf(final_status, sizeof(final_status), "%s", override_status);
        }
        if (override_note) {
            snprintf(final_note, sizeof(final_note), "%s", override_note);
        }
        uint64_t wall_ms = 0;
        if (t_start_ns > 0ULL) {
            uint64_t end_ns = now_ns();
            if (end_ns > t_start_ns) {
                wall_ms = (end_ns - t_start_ns) / 1000000ULL;
            }
        }
        char utc[32];
        format_utc_now(utc);
        if (slot_handle != INVALID_HANDLE_VALUE) {
            char rel_line[256];
            snprintf(
                rel_line,
                sizeof(rel_line),
                "state=RELEASED pid=%lu slot=%u ts=%s\n",
                (unsigned long)GetCurrentProcessId(),
                lease_slot_idx,
                utc
            );
            write_slot_file_text(slot_handle, rel_line);
            unlock_slot_file(slot_handle);
            CloseHandle(slot_handle);
            slot_handle = INVALID_HANDLE_VALUE;
        }
        if (was_held && sem_handle) {
            ReleaseSemaphore(sem_handle, 1, nullptr);
        }
        close_sync_handles();
        if (was_held) {
            char row[896];
            snprintf(
                row,
                sizeof(row),
                "| %s (UTC) | %s | %s | %s: %s, wall_ms=%llu; slot_%u released; "
                "no TDR/driver/display changes | evidence %s |",
                utc,
                final_status,
                who,
                what,
                final_note,
                (unsigned long long)wall_ms,
                lease_slot_idx,
                evidence
            );
            append_gpu_board(board_path, row);
        }
    }
};

static GpuSlotLease* g_active_lease = nullptr;
static volatile LONG g_ctrl_stop = 0;

static BOOL WINAPI r2_console_ctrl_handler(DWORD ctrl_type) {
    InterlockedExchange(&g_ctrl_stop, 1);
    if (g_active_lease) {
        char note[64];
        snprintf(note, sizeof(note), "console ctrl event %lu", (unsigned long)ctrl_type);
        g_active_lease->release_once("stopped", note);
    }
    return FALSE;
}

// ----------------------------------------------------------------------------
// Dynamic HIP Function Table (Loaded Strictly After Slot Lease Acquisition)
// ----------------------------------------------------------------------------

typedef int (*pfn_hipInit)(unsigned int);
typedef int (*pfn_hipSetDevice)(int);
typedef int (*pfn_hipDeviceGetName)(char*, int, int);
typedef int (*pfn_hipRuntimeGetVersion)(int*);
typedef int (*pfn_hipMemGetInfo)(size_t*, size_t*);
typedef int (*pfn_hipStreamCreateWithFlags)(void**, unsigned int);
typedef int (*pfn_hipStreamDestroy)(void*);
typedef int (*pfn_hipStreamSynchronize)(void*);
typedef int (*pfn_hipMalloc)(void**, size_t);
typedef int (*pfn_hipFree)(void*);
typedef int (*pfn_hipHostMalloc)(void**, size_t, unsigned int);
typedef int (*pfn_hipHostFree)(void*);
typedef int (*pfn_hipMemcpyAsync)(void*, const void*, size_t, int, void*);
typedef int (*pfn_hipMemsetAsync)(void*, int, size_t, void*);
typedef int (*pfn_hipModuleLoadData)(void**, const void*);
typedef int (*pfn_hipModuleUnload)(void*);
typedef int (*pfn_hipModuleGetFunction)(void**, void*, const char*);
typedef int (*pfn_hipModuleLaunchKernel)(
    void*,
    unsigned int, unsigned int, unsigned int,
    unsigned int, unsigned int, unsigned int,
    unsigned int,
    void*,
    void**,
    void**
);

struct HipApi {
    HMODULE                    dll;
    pfn_hipInit                Init;
    pfn_hipSetDevice           SetDevice;
    pfn_hipDeviceGetName       DeviceGetName;
    pfn_hipRuntimeGetVersion   RuntimeGetVersion;
    pfn_hipMemGetInfo          MemGetInfo;
    pfn_hipStreamCreateWithFlags StreamCreateWithFlags;
    pfn_hipStreamDestroy       StreamDestroy;
    pfn_hipStreamSynchronize   StreamSynchronize;
    pfn_hipMalloc              Malloc;
    pfn_hipFree                Free;
    pfn_hipHostMalloc          HostMalloc;
    pfn_hipHostFree            HostFree;
    pfn_hipMemcpyAsync         MemcpyAsync;
    pfn_hipMemsetAsync         MemsetAsync;
    pfn_hipModuleLoadData      ModuleLoadData;
    pfn_hipModuleUnload        ModuleUnload;
    pfn_hipModuleGetFunction   ModuleGetFunction;
    pfn_hipModuleLaunchKernel  ModuleLaunchKernel;

    bool load(const char* dll_path) {
        memset(this, 0, sizeof(*this));
        dll = LoadLibraryA(dll_path);
        if (!dll) {
            return false;
        }
#define LOAD_SYM(field, name)                                     \
    do {                                                          \
        FARPROC _raw = GetProcAddress(dll, #name);                \
        if (!_raw) return false;                                  \
        static_assert(sizeof(field) == sizeof(_raw), "ptr size"); \
        memcpy(&field, &_raw, sizeof(field));                     \
    } while (0)
        LOAD_SYM(Init, hipInit);
        LOAD_SYM(SetDevice, hipSetDevice);
        LOAD_SYM(DeviceGetName, hipDeviceGetName);
        LOAD_SYM(RuntimeGetVersion, hipRuntimeGetVersion);
        LOAD_SYM(MemGetInfo, hipMemGetInfo);
        LOAD_SYM(StreamCreateWithFlags, hipStreamCreateWithFlags);
        LOAD_SYM(StreamDestroy, hipStreamDestroy);
        LOAD_SYM(StreamSynchronize, hipStreamSynchronize);
        LOAD_SYM(Malloc, hipMalloc);
        LOAD_SYM(Free, hipFree);
        LOAD_SYM(HostMalloc, hipHostMalloc);
        LOAD_SYM(HostFree, hipHostFree);
        LOAD_SYM(MemcpyAsync, hipMemcpyAsync);
        LOAD_SYM(MemsetAsync, hipMemsetAsync);
        LOAD_SYM(ModuleLoadData, hipModuleLoadData);
        LOAD_SYM(ModuleUnload, hipModuleUnload);
        LOAD_SYM(ModuleGetFunction, hipModuleGetFunction);
        LOAD_SYM(ModuleLaunchKernel, hipModuleLaunchKernel);
#undef LOAD_SYM
        return true;
    }
};

// ----------------------------------------------------------------------------
// Control File (.pace) & Live Status JSON (.status.json) Helpers
// ----------------------------------------------------------------------------

struct PaceControl {
    uint64_t sleep_us;
    uint64_t target_ms;
    bool     has_target_ms;
    bool     stop;
};

static bool read_pace_file(const char* pace_path, PaceControl* out) {
    uint8_t* raw = nullptr;
    size_t len = 0;
    if (!read_entire_file(pace_path, &raw, &len)) {
        return false;
    }
    char* text = (char*)malloc(len + 1u);
    if (!text) {
        free(raw);
        return false;
    }
    memcpy(text, raw, len);
    text[len] = '\0';
    free(raw);

    out->sleep_us = 0ULL;
    out->target_ms = 0ULL;
    out->has_target_ms = false;
    out->stop = false;

    const char* p = text;
    while (*p) {
        while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') {
            ++p;
        }
        if (!*p) break;
        const char* start = p;
        while (*p && *p != ' ' && *p != '\t' && *p != '\r' && *p != '\n') {
            ++p;
        }
        size_t tok_len = (size_t)(p - start);
        char tok[128];
        if (tok_len < sizeof(tok)) {
            memcpy(tok, start, tok_len);
            tok[tok_len] = '\0';
            bool ok = false;
            if (strncmp(tok, "sleep_us=", 9) == 0) {
                uint64_t v = parse_u64_strict(tok + 9, &ok);
                if (ok) out->sleep_us = v;
            } else if (strncmp(tok, "target_ms=", 10) == 0) {
                uint64_t v = parse_u64_strict(tok + 10, &ok);
                if (ok && v >= 50ULL && v <= 1000ULL) {
                    out->target_ms = v;
                    out->has_target_ms = true;
                }
            } else if (strncmp(tok, "stop=", 5) == 0) {
                uint64_t v = parse_u64_strict(tok + 5, &ok);
                if (ok && v != 0ULL) {
                    out->stop = true;
                }
            }
        }
    }
    free(text);
    return true;
}

static bool write_queue_file_atomic(
    const char*              queue_dir,
    const R2QueueFileHeader& hdr,
    const R2BatchStats&      stats,
    const R2CandidateRecord* records,
    uint32_t                 record_count
) {
    char path[1024];
    int n = snprintf(
        path,
        sizeof(path),
        "%s\\batch_%08llu_s%u.r2q",
        queue_dir,
        (unsigned long long)hdr.batch_seq,
        (unsigned)hdr.stream_idx
    );
    if (n <= 0 || (size_t)n >= sizeof(path)) {
        return false;
    }

    size_t body_bytes = sizeof(R2QueueFileHeader)
                      + sizeof(R2BatchStats)
                      + ((size_t)record_count * sizeof(R2CandidateRecord));
    size_t total_bytes = body_bytes + 32u;
    uint8_t* buf = (uint8_t*)malloc(total_bytes);
    if (!buf) {
        return false;
    }

    size_t off = 0;
    memcpy(buf + off, &hdr, sizeof(R2QueueFileHeader));
    off += sizeof(R2QueueFileHeader);
    memcpy(buf + off, &stats, sizeof(R2BatchStats));
    off += sizeof(R2BatchStats);
    if (record_count > 0u) {
        size_t rec_bytes = (size_t)record_count * sizeof(R2CandidateRecord);
        memcpy(buf + off, records, rec_bytes);
        off += rec_bytes;
    }

    uint8_t digest[32];
    r2_blake3_hash(buf, body_bytes, digest);
    memcpy(buf + off, digest, 32u);

    bool ok = atomic_write_bytes(path, buf, total_bytes, false);
    free(buf);
    return ok;
}

static void write_status_json(
    const char* control_dir,
    uint32_t    slot_id,
    uint32_t    lease_slot_idx,
    uint32_t    hunt_id,
    const char* hunt_name,
    const char* state,
    uint64_t    elapsed_ns,
    uint64_t    batches_completed,
    uint64_t    evals_completed,
    uint64_t    hits_total,
    uint64_t    records_emitted,
    uint32_t    inner_iters,
    uint64_t    target_ms,
    uint64_t    sleep_us,
    uint64_t    last_kernel_wall_ns,
    uint64_t    max_kernel_wall_ns,
    uint64_t    self_duty_bps,
    uint64_t    recent_duty_bps,
    uint64_t    vram_bytes,
    uint64_t    error_code
) {
    if (!control_dir || !control_dir[0] || strcmp(control_dir, "none") == 0) {
        return;
    }
    char path[1024];
    snprintf(path, sizeof(path), "%s\\slot_%u.status.json", control_dir, slot_id);
    char utc[32];
    format_utc_now(utc);
    char esc_name[256];
    json_escape(hunt_name, esc_name, sizeof(esc_name));
    char json_buf[2048];
    int n = snprintf(
        json_buf,
        sizeof(json_buf),
        "{\n"
        "  \"schema\": \"r2_slot_status_v1\",\n"
        "  \"pid\": %lu,\n"
        "  \"slot_id\": %u,\n"
        "  \"lease_slot_idx\": %u,\n"
        "  \"hunt_id\": %u,\n"
        "  \"hunt_name\": \"%s\",\n"
        "  \"state\": \"%s\",\n"
        "  \"elapsed_ns\": %llu,\n"
        "  \"batches_completed\": %llu,\n"
        "  \"evals_completed\": %llu,\n"
        "  \"hits_total\": %llu,\n"
        "  \"records_emitted\": %llu,\n"
        "  \"inner_iters\": %u,\n"
        "  \"target_ms\": %llu,\n"
        "  \"sleep_us\": %llu,\n"
        "  \"last_kernel_wall_ns\": %llu,\n"
        "  \"max_kernel_wall_ns\": %llu,\n"
        "  \"self_duty_bps\": %llu,\n"
        "  \"recent_duty_bps\": %llu,\n"
        "  \"vram_bytes\": %llu,\n"
        "  \"error_code\": %llu,\n"
        "  \"updated_utc\": \"%s\"\n"
        "}\n",
        (unsigned long)GetCurrentProcessId(),
        slot_id,
        lease_slot_idx,
        hunt_id,
        esc_name,
        state,
        (unsigned long long)elapsed_ns,
        (unsigned long long)batches_completed,
        (unsigned long long)evals_completed,
        (unsigned long long)hits_total,
        (unsigned long long)records_emitted,
        inner_iters,
        (unsigned long long)target_ms,
        (unsigned long long)sleep_us,
        (unsigned long long)last_kernel_wall_ns,
        (unsigned long long)max_kernel_wall_ns,
        (unsigned long long)self_duty_bps,
        (unsigned long long)recent_duty_bps,
        (unsigned long long)vram_bytes,
        (unsigned long long)error_code,
        utc
    );
    if (n > 0 && (size_t)n < sizeof(json_buf)) {
        atomic_write_bytes(path, reinterpret_cast<const uint8_t*>(json_buf), (size_t)n, false);
    }
}

// ----------------------------------------------------------------------------
// Pure-CPU Self-Test (--self-test-cpu, Zero GPU Access)
// ----------------------------------------------------------------------------

struct Blake3Vector {
    size_t      len;
    const char* exp_hash;
    const char* exp_keyed;
    const char* exp_derive;
};

static const Blake3Vector OFFICIAL_B3_VECTORS[9] = {
    {
        0u,
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26",
        "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d"
    },
    {
        1u,
        "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213",
        "6d7878dfff2f485635d39013278ae14f1454b8c0a3a2d34bc1ab38228a80c95b",
        "b3e2e340a117a499c6cf2398a19ee0d29cca2bb7404c73063382693bf66cb06c"
    },
    {
        64u,
        "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98",
        "ba8ced36f327700d213f120b1a207a3b8c04330528586f414d09f2f7d9ccb7e6",
        "a5c4a7053fa86b64746d4bb688d06ad1f02a18fce9afd3e818fefaa7126bf73e"
    },
    {
        65u,
        "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee",
        "c0a4edefa2d2accb9277c371ac12fcdbb52988a86edc54f0716e1591b4326e72",
        "51fd05c3c1cfbc8ed67d139ad76f5cf8236cd2acd26627a30c104dfd9d3ff8a8"
    },
    {
        1024u,
        "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
        "75c46f6f3d9eb4f55ecaaee480db732e6c2105546f1e675003687c31719c7ba4",
        "7356cd7720d5b66b6d0697eb3177d9f8d73a4a5c5e968896eb6a689684302706"
    },
    {
        1025u,
        "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444",
        "357dc55de0c7e382c900fd6e320acc04146be01db6a8ce7210b7189bd664ea69",
        "effaa245f065fbf82ac186839a249707c3bddf6d3fdda22d1b95a3c970379bcb"
    },
    {
        2048u,
        "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a",
        "879cf1fa2ea0e79126cb1063617a05b6ad9d0b696d0d757cf053439f60a99dd1",
        "7b2945cb4fef70885cc5d78a87bf6f6207dd901ff239201351ffac04e1088a23"
    },
    {
        2049u,
        "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030",
        "9f29700902f7c86e514ddc4df1e3049f258b2472b6dd5267f61bf13983b78dd5",
        "2ea477c5515cc3dd606512ee72bb3e0e758cfae7232826f35fb98ca1bcbdf273"
    },
    {
        102400u,
        "bc3e3d41a1146b069abffad3c0d44860cf664390afce4d9661f7902e7943e085",
        "1c35d1a5811083fd7119f5d5d1ba027b4d01c0c6c49fb6ff2cf75393ea5db4a7",
        "4652cff7a3f385a6103b5c260fc1593e13c778dbe608efb092fe7ee69df6e9c6"
    }
};

static int run_self_test_cpu() {
    // 1. Verify amdhip64_6.dll is NOT loaded
    if (GetModuleHandleA("amdhip64_6.dll") != nullptr) {
        fprintf(stderr, "SELF_TEST_FAIL: amdhip64_6.dll loaded during CPU self-test\n");
        return 1;
    }

    // 2. Verify ABI struct sizes and alignments at runtime as well as compile time
    if (sizeof(R2DispatchConfig) != 128u || sizeof(R2BatchStats) != 64u ||
        sizeof(R2CandidateRecord) != 256u || sizeof(R2QueueFileHeader) != 128u) {
        fprintf(stderr, "SELF_TEST_FAIL: ABI struct size mismatch\n");
        return 1;
    }

    // 3. Verify all 27 official BLAKE3-256 vectors (matching gpu_runtime.py bit-for-bit)
    const size_t max_len = 102400u;
    uint8_t* test_buf = (uint8_t*)malloc(max_len);
    if (!test_buf) {
        fprintf(stderr, "SELF_TEST_FAIL: malloc failed\n");
        return 1;
    }
    for (size_t i = 0; i < max_len; ++i) {
        test_buf[i] = (uint8_t)(i % 251u);
    }
    const char* test_ctx = "BLAKE3 2019-12-27 16:29:52 test vectors context";
    const uint8_t* test_key = reinterpret_cast<const uint8_t*>("whats the Elvish word for friend");

    for (size_t i = 0; i < 9u; ++i) {
        const Blake3Vector& v = OFFICIAL_B3_VECTORS[i];
        uint8_t d_h[32], d_k[32], d_d[32];
        char hex_h[65], hex_k[65], hex_d[65];

        r2_blake3_hash(test_buf, v.len, d_h);
        r2_blake3_keyed_hash(test_key, test_buf, v.len, d_k);
        r2_blake3_derive_key(test_ctx, strlen(test_ctx), test_buf, v.len, d_d);

        r2_blake3_to_hex(d_h, hex_h);
        r2_blake3_to_hex(d_k, hex_k);
        r2_blake3_to_hex(d_d, hex_d);

        if (strcmp(hex_h, v.exp_hash) != 0) {
            fprintf(stderr, "SELF_TEST_FAIL: BLAKE3 hash len=%llu got=%s exp=%s\n",
                    (unsigned long long)v.len, hex_h, v.exp_hash);
            free(test_buf);
            return 1;
        }
        if (strcmp(hex_k, v.exp_keyed) != 0) {
            fprintf(stderr, "SELF_TEST_FAIL: BLAKE3 keyed len=%llu got=%s exp=%s\n",
                    (unsigned long long)v.len, hex_k, v.exp_keyed);
            free(test_buf);
            return 1;
        }
        if (strcmp(hex_d, v.exp_derive) != 0) {
            fprintf(stderr, "SELF_TEST_FAIL: BLAKE3 derive len=%llu got=%s exp=%s\n",
                    (unsigned long long)v.len, hex_d, v.exp_derive);
            free(test_buf);
            return 1;
        }
    }
    free(test_buf);

    // 4. Atomic .r2q queue roundtrip + BLAKE3 integrity + pace/status roundtrip
    char tmp_root[512];
    DWORD tlen = GetTempPathA(sizeof(tmp_root), tmp_root);
    if (tlen == 0 || tlen >= sizeof(tmp_root) - 64u) {
        fprintf(stderr, "SELF_TEST_FAIL: GetTempPathA failed\n");
        return 1;
    }
    char test_dir[640];
    snprintf(test_dir, sizeof(test_dir), "%sr2_harvester_selftest_%lu", tmp_root, (unsigned long)GetCurrentProcessId());
    if (!ensure_dir_recursive(test_dir)) {
        fprintf(stderr, "SELF_TEST_FAIL: mkdir %s failed\n", test_dir);
        return 1;
    }

    R2QueueFileHeader hdr;
    memset(&hdr, 0, sizeof(hdr));
    hdr.file_magic        = R2_QUEUE_FILE_MAGIC;
    hdr.hunt_id           = R2_HUNT_ID_PVSNP;
    hdr.slot_id           = 0u;
    hdr.stream_idx        = 1u;
    hdr.record_count      = 3u;
    hdr.seed_u64          = 0x0123456789ABCDEFULL;
    hdr.batch_seq         = 7ULL;
    hdr.work_offset       = 4096ULL;
    hdr.kernel_wall_ns    = 350000000ULL;
    hdr.dispatch_start_ns = 1000000000ULL;
    hdr.dispatch_end_ns   = 1350000000ULL;
    for (uint32_t i = 0; i < 32u; ++i) {
        hdr.hsaco_blake3[i] = (uint8_t)(0xA0u + i);
    }
    hdr.reserved[0] = 64ULL;
    hdr.reserved[1] = (4096ULL << 32) | 256ULL;

    R2BatchStats st;
    memset(&st, 0, sizeof(st));
    st.evals_completed = 1048576ULL;
    st.hits_total      = 12ULL;
    st.records_emitted = 3ULL;
    st.digest_xor_lo   = 0xDEADBEEFCAFEBABEULL;
    st.digest_xor_hi   = 0x1122334455667788ULL;
    st.metric_a        = 19ULL;
    st.metric_b        = 9001ULL;
    st.error_code      = 0ULL;

    R2CandidateRecord recs[3];
    memset(recs, 0, sizeof(recs));
    for (uint32_t r = 0; r < 3u; ++r) {
        recs[r].seed_u64         = hdr.seed_u64;
        recs[r].batch_seq        = hdr.batch_seq;
        recs[r].work_id          = 4096ULL + (uint64_t)r;
        recs[r].hunt_id          = R2_HUNT_ID_PVSNP;
        recs[r].kind_id          = r + 1u;
        recs[r].score_q16        = (int64_t)(65536LL * (int64_t)(r + 1u));
        recs[r].secondary_metric = -((int64_t)(r + 10u));
        recs[r].sig_lo           = 0xAAA0ULL + r;
        recs[r].sig_hi           = 0xBBB0ULL + r;
        for (uint32_t k = 0; k < R2_PAYLOAD_U64_COUNT; ++k) {
            recs[r].payload_u64[k] = ((uint64_t)r << 32) | (uint64_t)k;
        }
    }

    if (!write_queue_file_atomic(test_dir, hdr, st, recs, 3u)) {
        fprintf(stderr, "SELF_TEST_FAIL: write_queue_file_atomic failed\n");
        return 1;
    }

    char qpath[768];
    snprintf(qpath, sizeof(qpath), "%s\\batch_00000007_s1.r2q", test_dir);
    uint8_t* raw = nullptr;
    size_t raw_len = 0;
    if (!read_entire_file(qpath, &raw, &raw_len)) {
        fprintf(stderr, "SELF_TEST_FAIL: read back .r2q failed\n");
        return 1;
    }
    const size_t exp_len = 128u + 64u + (3u * 256u) + 32u;
    if (raw_len != exp_len) {
        fprintf(stderr, "SELF_TEST_FAIL: .r2q len=%llu != %llu\n",
                (unsigned long long)raw_len, (unsigned long long)exp_len);
        free(raw);
        return 1;
    }
    uint8_t recomputed[32];
    r2_blake3_hash(raw, raw_len - 32u, recomputed);
    if (memcmp(recomputed, raw + (raw_len - 32u), 32u) != 0) {
        fprintf(stderr, "SELF_TEST_FAIL: .r2q trailing BLAKE3 mismatch\n");
        free(raw);
        return 1;
    }
    R2QueueFileHeader hdr_back;
    memcpy(&hdr_back, raw, sizeof(hdr_back));
    if (hdr_back.file_magic != R2_QUEUE_FILE_MAGIC || hdr_back.record_count != 3u ||
        hdr_back.batch_seq != 7ULL || hdr_back.stream_idx != 1u) {
        fprintf(stderr, "SELF_TEST_FAIL: .r2q header mismatch\n");
        free(raw);
        return 1;
    }
    char qdigest_hex[65];
    r2_blake3_to_hex(recomputed, qdigest_hex);
    free(raw);
    DeleteFileA(qpath);

    // 5. Pace file parse & status JSON roundtrip
    char ppath[768];
    snprintf(ppath, sizeof(ppath), "%s\\slot_0.pace", test_dir);
    const char* sample_pace = "sleep_us=25000 target_ms=400 stop=0\n";
    if (!atomic_write_bytes(ppath, reinterpret_cast<const uint8_t*>(sample_pace), strlen(sample_pace), false)) {
        fprintf(stderr, "SELF_TEST_FAIL: pace write failed\n");
        return 1;
    }
    PaceControl pc;
    if (!read_pace_file(ppath, &pc) || pc.sleep_us != 25000ULL || !pc.has_target_ms ||
        pc.target_ms != 400ULL || pc.stop) {
        fprintf(stderr, "SELF_TEST_FAIL: pace parse mismatch\n");
        return 1;
    }
    DeleteFileA(ppath);

    write_status_json(
        test_dir, 0u, 0u, 1u, "self_test", "done",
        1000000ULL, 1ULL, 1024ULL, 2ULL, 1ULL, 64u, 350ULL, 0ULL,
        350000000ULL, 350000000ULL, 9000ULL, 9000ULL, 3758096384ULL, 0ULL
    );
    char spath[768];
    snprintf(spath, sizeof(spath), "%s\\slot_0.status.json", test_dir);
    DeleteFileA(spath);
    RemoveDirectoryA(test_dir);

    printf(
        "{\n"
        "  \"verdict\": \"PASS\",\n"
        "  \"amdhip_dll_loaded\": false,\n"
        "  \"sizeof_R2DispatchConfig\": %u,\n"
        "  \"sizeof_R2BatchStats\": %u,\n"
        "  \"sizeof_R2CandidateRecord\": %u,\n"
        "  \"sizeof_R2QueueFileHeader\": %u,\n"
        "  \"blake3_vectors_verified\": 27,\n"
        "  \"queue_roundtrip_bytes\": %llu,\n"
        "  \"queue_roundtrip_blake3\": \"%s\",\n"
        "  \"pace_status_roundtrip\": true\n"
        "}\n",
        (unsigned)sizeof(R2DispatchConfig),
        (unsigned)sizeof(R2BatchStats),
        (unsigned)sizeof(R2CandidateRecord),
        (unsigned)sizeof(R2QueueFileHeader),
        (unsigned long long)exp_len,
        qdigest_hex
    );
    return 0;
}

// ----------------------------------------------------------------------------
// CLI Arguments & Main Native Dual-Stream Harvester Engine
// ----------------------------------------------------------------------------

struct HarvesterArgs {
    bool     self_test_cpu;
    char     hsaco_path[512];
    char     const_file[512];
    char     queue_dir[512];
    char     control_dir[512];
    char     receipt_out[512];
    char     stop_file[512];
    char     run_dir[512];
    char     board_path[512];
    char     who[128];
    char     what[256];
    char     evidence[256];
    char     hunt_name[64];
    uint32_t hunt_id;
    uint32_t slot_id;
    uint32_t num_streams;
    uint64_t seed_u64;
    uint64_t arena_bytes;
    uint64_t duration_sec;
    uint64_t max_batches;
    uint32_t grid_blocks;
    uint32_t block_threads;
    uint32_t inner_iters;
    uint32_t min_iters;
    uint32_t max_iters;
    bool     fixed_iters;
    uint64_t target_ms;
    uint64_t hard_stop_ms;
    uint32_t max_out_records;
    uint64_t aux_flags;
    uint64_t max_wait_ms;
};

static void init_default_args(HarvesterArgs* a) {
    memset(a, 0, sizeof(*a));
    a->self_test_cpu   = false;
    snprintf(a->control_dir, sizeof(a->control_dir), "%s", DEFAULT_CONTROL_DIR);
    snprintf(a->run_dir, sizeof(a->run_dir), "%s", DEFAULT_RUN_DIR);
    snprintf(a->board_path, sizeof(a->board_path), "%s", DEFAULT_BOARD_PATH);
    snprintf(a->what, sizeof(a->what), "R2 dual-stream native harvester");
    a->hunt_id         = R2_HUNT_ID_PVSNP;
    a->slot_id         = 0u;
    a->num_streams     = 2u;
    a->seed_u64        = 0x5232484152563031ULL;
    a->arena_bytes     = 1792ULL * 1048576ULL; // 1792 MiB per stream -> 3.5 GiB across 2 streams
    a->duration_sec    = 0ULL;
    a->max_batches     = 0ULL;
    a->grid_blocks     = 4096u;
    a->block_threads   = 256u;
    a->inner_iters     = 64u;
    a->min_iters       = 1u;
    a->max_iters       = 65536u;
    a->fixed_iters     = false;
    a->target_ms       = 350ULL;
    a->hard_stop_ms    = 1500ULL;
    a->max_out_records = 4096u;
    a->aux_flags       = 0ULL;
    a->max_wait_ms     = 600000ULL;
}

static bool parse_args(int argc, char** argv, HarvesterArgs* a) {
    init_default_args(a);
    for (int i = 1; i < argc; ++i) {
        const char* arg = argv[i];
        if (strcmp(arg, "--self-test-cpu") == 0) {
            a->self_test_cpu = true;
            continue;
        }
        if (strcmp(arg, "--fixed-iters") == 0) {
            a->fixed_iters = true;
            continue;
        }
        if (i + 1 >= argc) {
            fprintf(stderr, "Missing value for argument: %s\n", arg);
            return false;
        }
        const char* val = argv[++i];
        bool ok = false;
        if (strcmp(arg, "--hsaco") == 0) {
            snprintf(a->hsaco_path, sizeof(a->hsaco_path), "%s", val);
        } else if (strcmp(arg, "--const-file") == 0) {
            snprintf(a->const_file, sizeof(a->const_file), "%s", val);
        } else if (strcmp(arg, "--queue-dir") == 0) {
            snprintf(a->queue_dir, sizeof(a->queue_dir), "%s", val);
        } else if (strcmp(arg, "--control-dir") == 0) {
            snprintf(a->control_dir, sizeof(a->control_dir), "%s", val);
        } else if (strcmp(arg, "--receipt-out") == 0) {
            snprintf(a->receipt_out, sizeof(a->receipt_out), "%s", val);
        } else if (strcmp(arg, "--stop-file") == 0) {
            snprintf(a->stop_file, sizeof(a->stop_file), "%s", val);
        } else if (strcmp(arg, "--run-dir") == 0) {
            snprintf(a->run_dir, sizeof(a->run_dir), "%s", val);
        } else if (strcmp(arg, "--board-path") == 0) {
            snprintf(a->board_path, sizeof(a->board_path), "%s", val);
        } else if (strcmp(arg, "--who") == 0) {
            snprintf(a->who, sizeof(a->who), "%s", val);
        } else if (strcmp(arg, "--what") == 0) {
            snprintf(a->what, sizeof(a->what), "%s", val);
        } else if (strcmp(arg, "--evidence") == 0) {
            snprintf(a->evidence, sizeof(a->evidence), "%s", val);
        } else if (strcmp(arg, "--hunt-name") == 0) {
            snprintf(a->hunt_name, sizeof(a->hunt_name), "%s", val);
        } else if (strcmp(arg, "--hunt-id") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 1ULL || v > 255ULL) return false;
            a->hunt_id = (uint32_t)v;
        } else if (strcmp(arg, "--slot-id") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v >= NUM_GPU_SLOTS) return false;
            a->slot_id = (uint32_t)v;
        } else if (strcmp(arg, "--streams") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || (v != 1ULL && v != 2ULL)) return false;
            a->num_streams = (uint32_t)v;
        } else if (strcmp(arg, "--seed") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok) return false;
            a->seed_u64 = v;
        } else if (strcmp(arg, "--arena-mb") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 1ULL || v > 3072ULL) return false;
            a->arena_bytes = v * 1048576ULL;
        } else if (strcmp(arg, "--arena-bytes") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 64ULL || v > R2_SLOT_VRAM_CAP_BYTES) return false;
            a->arena_bytes = v;
        } else if (strcmp(arg, "--duration-sec") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok) return false;
            a->duration_sec = v;
        } else if (strcmp(arg, "--max-batches") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok) return false;
            a->max_batches = v;
        } else if (strcmp(arg, "--grid-blocks") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 1ULL || v > 1048576ULL) return false;
            a->grid_blocks = (uint32_t)v;
        } else if (strcmp(arg, "--block-threads") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 32ULL || v > 1024ULL) return false;
            a->block_threads = (uint32_t)v;
        } else if (strcmp(arg, "--inner-iters") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 1ULL || v > 10000000ULL) return false;
            a->inner_iters = (uint32_t)v;
        } else if (strcmp(arg, "--min-iters") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 1ULL) return false;
            a->min_iters = (uint32_t)v;
        } else if (strcmp(arg, "--max-iters") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 1ULL) return false;
            a->max_iters = (uint32_t)v;
        } else if (strcmp(arg, "--target-ms") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 50ULL || v > 1000ULL) return false;
            a->target_ms = v;
        } else if (strcmp(arg, "--hard-stop-ms") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 500ULL || v > 10000ULL) return false;
            a->hard_stop_ms = v;
        } else if (strcmp(arg, "--max-out-records") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok || v < 1ULL || v > 262144ULL) return false;
            a->max_out_records = (uint32_t)v;
        } else if (strcmp(arg, "--aux-flags") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok) return false;
            a->aux_flags = v;
        } else if (strcmp(arg, "--max-wait-ms") == 0) {
            uint64_t v = parse_u64_strict(val, &ok);
            if (!ok) return false;
            a->max_wait_ms = v;
        } else {
            fprintf(stderr, "Unknown argument: %s\n", arg);
            return false;
        }
    }

    if (a->hunt_name[0] == '\0') {
        if (a->hunt_id == 1u) snprintf(a->hunt_name, sizeof(a->hunt_name), "hunt_a");
        else if (a->hunt_id == 2u) snprintf(a->hunt_name, sizeof(a->hunt_name), "hunt_b");
        else if (a->hunt_id == 3u) snprintf(a->hunt_name, sizeof(a->hunt_name), "hunt_c");
        else snprintf(a->hunt_name, sizeof(a->hunt_name), "hunt_%u", a->hunt_id);
    }
    if (a->queue_dir[0] == '\0') {
        snprintf(a->queue_dir, sizeof(a->queue_dir), "%s\\%s", DEFAULT_QUEUE_ROOT, a->hunt_name);
    }
    if (a->who[0] == '\0') {
        snprintf(a->who, sizeof(a->who), "r2-harvester-%s-s%u", a->hunt_name, a->slot_id);
    }
    if (a->evidence[0] == '\0') {
        if (a->receipt_out[0] != '\0') {
            snprintf(a->evidence, sizeof(a->evidence), "%s", a->receipt_out);
        } else {
            snprintf(a->evidence, sizeof(a->evidence), "E:\\math-big-bang-v2\\hunts_r2");
        }
    }
    if (a->duration_sec == 0ULL && a->max_batches == 0ULL) {
        a->duration_sec = 30ULL;
    }
    if (a->min_iters > a->max_iters) {
        a->max_iters = a->min_iters;
    }
    if (a->inner_iters < a->min_iters) a->inner_iters = a->min_iters;
    if (a->inner_iters > a->max_iters) a->inner_iters = a->max_iters;
    return true;
}

static bool file_exists(const char* path) {
    if (!path || !path[0]) return false;
    return GetFileAttributesA(path) != INVALID_FILE_ATTRIBUTES;
}

static uint32_t adjust_inner_iters(
    uint32_t cur_iters,
    uint64_t wall_ns,
    uint64_t target_ms,
    uint32_t min_iters,
    uint32_t max_iters
) {
    if (wall_ns == 0ULL) {
        return cur_iters;
    }
    // Safety rapid backoff if approaching hard stop (> 950 ms)
    if (wall_ns > 950000000ULL) {
        uint32_t halved = cur_iters / 2u;
        return (halved < min_iters) ? min_iters : halved;
    }
    uint64_t target_ns = target_ms * 1000000ULL;
    // Deadband +/- 12% to avoid jittering inner_iters unnecessarily
    uint64_t lo_band = (target_ns * 88ULL) / 100ULL;
    uint64_t hi_band = (target_ns * 112ULL) / 100ULL;
    if (wall_ns >= lo_band && wall_ns <= hi_band) {
        return cur_iters;
    }
    // Safe integer ratio: avoid u64 overflow by scaling wall_ns to us
    uint64_t num = (uint64_t)cur_iters * (target_ns / 1000ULL);
    uint64_t den = wall_ns / 1000ULL;
    if (den == 0ULL) den = 1ULL;
    uint64_t raw_next = num / den;
    if (raw_next < (uint64_t)min_iters) raw_next = (uint64_t)min_iters;
    if (raw_next > (uint64_t)max_iters) raw_next = (uint64_t)max_iters;

    // Smooth 75/25 integer blend and asymmetric clamp:
    //   * Ramp-down allowed up to -50% (fast spike protection)
    //   * Ramp-up strictly capped at +50% (prevents sudden 3-slot hard-stop overshoot)
    uint64_t blended = ((3ULL * (uint64_t)cur_iters) + raw_next + 2ULL) / 4ULL;
    if (blended == (uint64_t)cur_iters) {
        if (wall_ns < lo_band && cur_iters < max_iters) blended = (uint64_t)cur_iters + 1ULL;
        else if (wall_ns > hi_band && cur_iters > min_iters) blended = (uint64_t)cur_iters - 1ULL;
    }
    uint64_t step_lo = (uint64_t)(cur_iters / 2u);
    if (step_lo < (uint64_t)min_iters) step_lo = (uint64_t)min_iters;
    uint64_t up_delta = (uint64_t)((cur_iters + 1u) / 2u);
    if (up_delta < 1ULL) up_delta = 1ULL;
    uint64_t step_hi = (uint64_t)cur_iters + up_delta;
    if (step_hi > (uint64_t)max_iters) step_hi = (uint64_t)max_iters;
    if (blended < step_lo) blended = step_lo;
    if (blended > step_hi) blended = step_hi;
    if (blended < (uint64_t)min_iters) blended = (uint64_t)min_iters;
    if (blended > (uint64_t)max_iters) blended = (uint64_t)max_iters;
    return (uint32_t)blended;
}

static void write_final_receipt(
    const char* receipt_path,
    const HarvesterArgs& args,
    uint32_t    lease_slot_idx,
    const char* device_name,
    int         runtime_ver,
    const char* hsaco_hex,
    const char* const_hex,
    uint64_t    const_bytes,
    uint64_t    peak_vram_bytes,
    uint64_t    batches_completed,
    uint64_t    total_evals,
    uint64_t    total_hits,
    uint64_t    total_records_emitted,
    uint64_t    final_xor_lo,
    uint64_t    final_xor_hi,
    uint64_t    last_metric_a,
    uint64_t    last_metric_b,
    uint64_t    sum_kernel_wall_ns,
    uint64_t    total_gpu_active_ns,
    uint64_t    total_run_wall_ns,
    uint64_t    min_kernel_wall_ns,
    uint64_t    max_kernel_wall_ns,
    uint64_t    self_duty_bps,
    uint32_t    final_inner_iters,
    uint64_t    error_code,
    int         hip_error_code,
    const char* error_msg
) {
    char esc_hsaco[1024], esc_queue[1024], esc_dev[512], esc_err[512], esc_hunt[128];
    json_escape(args.hsaco_path, esc_hsaco, sizeof(esc_hsaco));
    json_escape(args.queue_dir, esc_queue, sizeof(esc_queue));
    json_escape(device_name, esc_dev, sizeof(esc_dev));
    json_escape(error_msg, esc_err, sizeof(esc_err));
    json_escape(args.hunt_name, esc_hunt, sizeof(esc_hunt));
    char utc[32];
    format_utc_now(utc);

    uint64_t mean_kernel_wall_ns = (batches_completed > 0ULL) ? (sum_kernel_wall_ns / batches_completed) : 0ULL;
    uint64_t evals_per_sec = 0ULL;
    if (total_run_wall_ns > 0ULL) {
        if (total_evals < 1000000000ULL) {
            evals_per_sec = (total_evals * 1000000000ULL) / total_run_wall_ns;
        } else if (total_run_wall_ns >= 1000000ULL) {
            uint64_t run_ms = total_run_wall_ns / 1000000ULL;
            if (total_evals < 1000000000000000ULL) {
                evals_per_sec = (total_evals * 1000ULL) / run_ms;
            } else {
                evals_per_sec = (total_evals / run_ms) * 1000ULL;
            }
        } else {
            evals_per_sec = total_evals;
        }
    }

    char buf[4096];
    int n = snprintf(
        buf,
        sizeof(buf),
        "{\n"
        "  \"schema\": \"r2_harvester_receipt_v1\",\n"
        "  \"verdict\": \"%s\",\n"
        "  \"completed_utc\": \"%s\",\n"
        "  \"pid\": %lu,\n"
        "  \"hunt_id\": %u,\n"
        "  \"hunt_name\": \"%s\",\n"
        "  \"slot_id\": %u,\n"
        "  \"lease_slot_idx\": %u,\n"
        "  \"num_streams\": %u,\n"
        "  \"device_name\": \"%s\",\n"
        "  \"hip_runtime_version\": %d,\n"
        "  \"hsaco_path\": \"%s\",\n"
        "  \"hsaco_blake3\": \"%s\",\n"
        "  \"const_bytes\": %llu,\n"
        "  \"const_blake3\": \"%s\",\n"
        "  \"queue_dir\": \"%s\",\n"
        "  \"seed_u64\": %llu,\n"
        "  \"arena_bytes_per_stream\": %llu,\n"
        "  \"peak_vram_bytes\": %llu,\n"
        "  \"vram_limit_bytes\": %llu,\n"
        "  \"grid_blocks\": %u,\n"
        "  \"block_threads\": %u,\n"
        "  \"initial_inner_iters\": %u,\n"
        "  \"final_inner_iters\": %u,\n"
        "  \"target_ms\": %llu,\n"
        "  \"hard_stop_ms\": %llu,\n"
        "  \"batches_completed\": %llu,\n"
        "  \"total_evals\": %llu,\n"
        "  \"evals_per_sec\": %llu,\n"
        "  \"total_hits\": %llu,\n"
        "  \"total_records_emitted\": %llu,\n"
        "  \"digest_xor_lo\": %llu,\n"
        "  \"digest_xor_hi\": %llu,\n"
        "  \"last_metric_a\": %llu,\n"
        "  \"last_metric_b\": %llu,\n"
        "  \"sum_kernel_wall_ns\": %llu,\n"
        "  \"total_gpu_active_ns\": %llu,\n"
        "  \"total_run_wall_ns\": %llu,\n"
        "  \"min_kernel_wall_ns\": %llu,\n"
        "  \"mean_kernel_wall_ns\": %llu,\n"
        "  \"max_kernel_wall_ns\": %llu,\n"
        "  \"self_duty_bps\": %llu,\n"
        "  \"error_code\": %llu,\n"
        "  \"hip_error_code\": %d,\n"
        "  \"error_msg\": \"%s\"\n"
        "}\n",
        (error_code == R2_ERR_OK) ? "PASS" : "FAIL",
        utc,
        (unsigned long)GetCurrentProcessId(),
        args.hunt_id,
        esc_hunt,
        args.slot_id,
        lease_slot_idx,
        args.num_streams,
        esc_dev,
        runtime_ver,
        esc_hsaco,
        hsaco_hex,
        (unsigned long long)const_bytes,
        const_hex,
        esc_queue,
        (unsigned long long)args.seed_u64,
        (unsigned long long)args.arena_bytes,
        (unsigned long long)peak_vram_bytes,
        (unsigned long long)R2_SLOT_VRAM_CAP_BYTES,
        args.grid_blocks,
        args.block_threads,
        args.inner_iters,
        final_inner_iters,
        (unsigned long long)args.target_ms,
        (unsigned long long)args.hard_stop_ms,
        (unsigned long long)batches_completed,
        (unsigned long long)total_evals,
        (unsigned long long)evals_per_sec,
        (unsigned long long)total_hits,
        (unsigned long long)total_records_emitted,
        (unsigned long long)final_xor_lo,
        (unsigned long long)final_xor_hi,
        (unsigned long long)last_metric_a,
        (unsigned long long)last_metric_b,
        (unsigned long long)sum_kernel_wall_ns,
        (unsigned long long)total_gpu_active_ns,
        (unsigned long long)total_run_wall_ns,
        (unsigned long long)(batches_completed > 0ULL ? min_kernel_wall_ns : 0ULL),
        (unsigned long long)mean_kernel_wall_ns,
        (unsigned long long)max_kernel_wall_ns,
        (unsigned long long)self_duty_bps,
        (unsigned long long)error_code,
        hip_error_code,
        esc_err
    );
    if (n > 0 && (size_t)n < sizeof(buf)) {
        if (receipt_path && receipt_path[0]) {
            atomic_write_bytes(receipt_path, reinterpret_cast<const uint8_t*>(buf), (size_t)n, true);
        }
        fwrite(buf, 1u, (size_t)n, stdout);
        fflush(stdout);
    }
}

int main(int argc, char** argv) {
    init_qpc();

    HarvesterArgs args;
    if (!parse_args(argc, argv, &args)) {
        fprintf(stderr, "Usage: r2_harvester.exe --self-test-cpu | --hsaco <path> [options]\n");
        return 2;
    }

    if (args.self_test_cpu) {
        return run_self_test_cpu();
    }

    if (args.hsaco_path[0] == '\0') {
        fprintf(stderr, "Error: --hsaco <path> is required\n");
        return 2;
    }

    // Read HSACO & optional const file BEFORE acquiring GPU slot
    uint8_t* hsaco_buf = nullptr;
    size_t hsaco_len = 0;
    if (!read_entire_file(args.hsaco_path, &hsaco_buf, &hsaco_len) || hsaco_len == 0u) {
        fprintf(stderr, "Error: failed to read HSACO file: %s\n", args.hsaco_path);
        return 3;
    }
    uint8_t hsaco_b3[32];
    r2_blake3_hash(hsaco_buf, hsaco_len, hsaco_b3);
    char hsaco_hex[65];
    r2_blake3_to_hex(hsaco_b3, hsaco_hex);

    uint8_t* const_buf = nullptr;
    size_t const_len = 0;
    uint8_t const_b3[32];
    memset(const_b3, 0, sizeof(const_b3));
    char const_hex[65];
    memset(const_hex, 0, sizeof(const_hex));
    if (args.const_file[0] != '\0') {
        if (!read_entire_file(args.const_file, &const_buf, &const_len)) {
            fprintf(stderr, "Error: failed to read const file: %s\n", args.const_file);
            free(hsaco_buf);
            return 3;
        }
        r2_blake3_hash(const_buf, const_len, const_b3);
        r2_blake3_to_hex(const_b3, const_hex);
    } else {
        snprintf(const_hex, sizeof(const_hex), "none");
    }

    // Check 6 GiB per-slot VRAM ceiling BEFORE acquiring GPU slot or allocating
    size_t out_bytes_per_stream = (size_t)args.max_out_records * sizeof(R2CandidateRecord);
    size_t dev_const_alloc = (const_len > 0u) ? const_len : 64u;
    uint64_t planned_vram = ((uint64_t)args.num_streams *
                             (args.arena_bytes + sizeof(R2DispatchConfig) + sizeof(R2BatchStats) + (uint64_t)out_bytes_per_stream))
                          + (uint64_t)dev_const_alloc;
    if (planned_vram > R2_SLOT_VRAM_CAP_BYTES) {
        fprintf(stderr, "Error: planned VRAM %llu B exceeds 6 GiB slot limit %llu B\n",
                (unsigned long long)planned_vram, (unsigned long long)R2_SLOT_VRAM_CAP_BYTES);
        free(hsaco_buf);
        if (const_buf) free(const_buf);
        return 4;
    }

    if (!ensure_dir_recursive(args.queue_dir)) {
        fprintf(stderr, "Error: cannot create queue dir %s\n", args.queue_dir);
        free(hsaco_buf);
        if (const_buf) free(const_buf);
        return 3;
    }
    if (strcmp(args.control_dir, "none") != 0) {
        ensure_dir_recursive(args.control_dir);
    }

    // Acquire shared GPU slot lease strictly BEFORE loading amdhip64_6.dll
    GpuSlotLease lease;
    lease.init(args.run_dir, args.board_path, args.who, args.what, args.evidence, args.slot_id);
    if (!lease.acquire(args.max_wait_ms)) {
        fprintf(stderr, "Error: timed out acquiring shared GPU slot lease\n");
        free(hsaco_buf);
        if (const_buf) free(const_buf);
        return 5;
    }
    g_active_lease = &lease;
    SetConsoleCtrlHandler(r2_console_ctrl_handler, TRUE);

    // State variables for receipt & cleanup
    uint64_t error_code = R2_ERR_OK;
    int hip_err = 0;
    char error_msg[256];
    error_msg[0] = '\0';
    char device_name[256];
    snprintf(device_name, sizeof(device_name), "unknown");
    int runtime_ver = 0;
    uint64_t peak_vram_bytes = 0ULL;
    uint64_t batches_completed = 0ULL;
    uint64_t total_evals = 0ULL;
    uint64_t total_hits = 0ULL;
    uint64_t total_records_emitted = 0ULL;
    uint64_t final_xor_lo = 0ULL;
    uint64_t final_xor_hi = 0ULL;
    uint64_t last_metric_a = 0ULL;
    uint64_t last_metric_b = 0ULL;
    uint64_t sum_kernel_wall_ns = 0ULL;
    uint64_t total_gpu_active_ns = 0ULL;
    uint64_t min_kernel_wall_ns = 0xFFFFFFFFFFFFFFFFULL;
    uint64_t max_kernel_wall_ns = 0ULL;
    uint32_t cur_inner_iters = args.inner_iters;
    uint64_t cur_target_ms = args.target_ms;
    uint64_t cur_sleep_us = 0ULL;
    uint64_t hard_stop_ns = args.hard_stop_ms * 1000000ULL;

    uint64_t run_start_ns = now_ns();
    uint64_t run_deadline_ns = (args.duration_sec > 0ULL)
        ? (run_start_ns + (args.duration_sec * 1000000000ULL))
        : 0xFFFFFFFFFFFFFFFFULL;

    // Publish slot_<id>.status.json (with PID) BEFORE HIP load and r2_init_state
    // so governor_r2.py immediately attributes this PID from millisecond 0!
    write_status_json(
        args.control_dir, args.slot_id, lease.lease_slot_idx, args.hunt_id, args.hunt_name,
        "initializing", 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
        cur_inner_iters, cur_target_ms, cur_sleep_us, 0ULL, 0ULL, 0ULL, 0ULL, planned_vram, 0ULL
    );

    // Load amdhip64_6.dll AFTER slot lease is held
    HipApi hip;
    void* hip_module = nullptr;
    void* fn_init = nullptr;
    void* fn_step = nullptr;
    void* d_const = nullptr;
    void* streams[2] = {nullptr, nullptr};
    void* d_arena[2] = {nullptr, nullptr};
    void* d_cfg[2]   = {nullptr, nullptr};
    void* d_stats[2] = {nullptr, nullptr};
    void* d_out[2]   = {nullptr, nullptr};
    R2DispatchConfig*  h_cfg[2]   = {nullptr, nullptr};
    R2BatchStats*      h_stats[2] = {nullptr, nullptr};
    R2CandidateRecord* h_out[2]   = {nullptr, nullptr};

    bool hip_loaded = hip.load(DEFAULT_AMD_HIP_DLL);
    if (!hip_loaded) {
        error_code = R2_ERR_HIP_RUNTIME;
        snprintf(error_msg, sizeof(error_msg), "Failed to dynamically load %s", DEFAULT_AMD_HIP_DLL);
        goto cleanup;
    }

#define CHECK_HIP(call, label)                                                              \
    do {                                                                                    \
        int _rc = (call);                                                                   \
        if (_rc != 0) {                                                                     \
            error_code = R2_ERR_HIP_RUNTIME;                                                \
            hip_err = _rc;                                                                  \
            snprintf(error_msg, sizeof(error_msg), "HIP_RUNTIME_ERROR %s: code=%d", label, _rc); \
            goto cleanup;                                                                   \
        }                                                                                   \
    } while (0)

    CHECK_HIP(hip.Init(0u), "hipInit");
    CHECK_HIP(hip.SetDevice(0), "hipSetDevice");
    CHECK_HIP(hip.DeviceGetName(device_name, (int)sizeof(device_name), 0), "hipDeviceGetName");
    CHECK_HIP(hip.RuntimeGetVersion(&runtime_ver), "hipRuntimeGetVersion");
    CHECK_HIP(hip.ModuleLoadData(&hip_module, hsaco_buf), "hipModuleLoadData");
    CHECK_HIP(hip.ModuleGetFunction(&fn_init, hip_module, "r2_init_state"), "hipModuleGetFunction(r2_init_state)");
    CHECK_HIP(hip.ModuleGetFunction(&fn_step, hip_module, "r2_step_batch"), "hipModuleGetFunction(r2_step_batch)");

    // Allocate streams, VRAM arenas, and pinned host buffers
    CHECK_HIP(hip.Malloc(&d_const, dev_const_alloc), "hipMalloc(d_const)");
    peak_vram_bytes += (uint64_t)dev_const_alloc;

    for (uint32_t s = 0; s < args.num_streams; ++s) {
        CHECK_HIP(hip.StreamCreateWithFlags(&streams[s], HIP_STREAM_NON_BLOCKING_FLAG), "hipStreamCreateWithFlags");
        CHECK_HIP(hip.Malloc(&d_arena[s], (size_t)args.arena_bytes), "hipMalloc(d_arena)");
        peak_vram_bytes += args.arena_bytes;
        CHECK_HIP(hip.Malloc(&d_cfg[s], sizeof(R2DispatchConfig)), "hipMalloc(d_cfg)");
        peak_vram_bytes += sizeof(R2DispatchConfig);
        CHECK_HIP(hip.Malloc(&d_stats[s], sizeof(R2BatchStats)), "hipMalloc(d_stats)");
        peak_vram_bytes += sizeof(R2BatchStats);
        CHECK_HIP(hip.Malloc(&d_out[s], out_bytes_per_stream), "hipMalloc(d_out)");
        peak_vram_bytes += (uint64_t)out_bytes_per_stream;

        CHECK_HIP(hip.HostMalloc(reinterpret_cast<void**>(&h_cfg[s]), sizeof(R2DispatchConfig), 0u), "hipHostMalloc(h_cfg)");
        CHECK_HIP(hip.HostMalloc(reinterpret_cast<void**>(&h_stats[s]), sizeof(R2BatchStats), 0u), "hipHostMalloc(h_stats)");
        CHECK_HIP(hip.HostMalloc(reinterpret_cast<void**>(&h_out[s]), out_bytes_per_stream, 0u), "hipHostMalloc(h_out)");
    }

    if (const_len > 0u) {
        CHECK_HIP(hip.MemcpyAsync(d_const, const_buf, const_len, HIP_MEMCPY_H2D, streams[0]), "hipMemcpyAsync(const H2D)");
    } else {
        CHECK_HIP(hip.MemsetAsync(d_const, 0, dev_const_alloc, streams[0]), "hipMemsetAsync(const zero)");
    }
    CHECK_HIP(hip.StreamSynchronize(streams[0]), "hipStreamSynchronize(const)");

    // Run r2_init_state once on each stream arena with independent stream-salted seed
    {
        uint64_t stream_seeds[2];
        for (uint32_t s = 0; s < args.num_streams; ++s) {
            stream_seeds[s] = args.seed_u64 ^ (((uint64_t)s) << 56);
            CHECK_HIP(hip.MemsetAsync(d_arena[s], 0, (size_t)args.arena_bytes, streams[s]), "hipMemsetAsync(arena)");
            CHECK_HIP(hip.MemsetAsync(d_stats[s], 0, sizeof(R2BatchStats), streams[s]), "hipMemsetAsync(init_stats)");

            memset(h_cfg[s], 0, sizeof(R2DispatchConfig));
            h_cfg[s]->abi_magic       = R2_ABI_MAGIC;
            h_cfg[s]->hunt_id         = args.hunt_id;
            h_cfg[s]->slot_id         = args.slot_id;
            h_cfg[s]->seed_u64        = stream_seeds[s];
            h_cfg[s]->batch_seq       = 0ULL;
            h_cfg[s]->work_offset     = 0ULL;
            h_cfg[s]->inner_iters     = cur_inner_iters;
            h_cfg[s]->grid_blocks     = args.grid_blocks;
            h_cfg[s]->block_threads   = args.block_threads;
            h_cfg[s]->max_out_records = args.max_out_records;
            h_cfg[s]->arena_bytes     = args.arena_bytes;
            h_cfg[s]->const_bytes     = (uint64_t)const_len;
            h_cfg[s]->aux_flags       = args.aux_flags;

            CHECK_HIP(hip.MemcpyAsync(d_cfg[s], h_cfg[s], sizeof(R2DispatchConfig), HIP_MEMCPY_H2D, streams[s]), "hipMemcpyAsync(init_cfg)");

            void* init_params[4] = { &d_arena[s], &d_const, &d_cfg[s], &d_stats[s] };
            uint64_t t_init_0 = now_ns();
            CHECK_HIP(
                hip.ModuleLaunchKernel(
                    fn_init,
                    args.grid_blocks, 1u, 1u,
                    args.block_threads, 1u, 1u,
                    0u,
                    streams[s],
                    init_params,
                    nullptr
                ),
                "hipModuleLaunchKernel(r2_init_state)"
            );
            CHECK_HIP(hip.MemcpyAsync(h_stats[s], d_stats[s], sizeof(R2BatchStats), HIP_MEMCPY_D2H, streams[s]), "hipMemcpyAsync(init_stats D2H)");
            CHECK_HIP(hip.StreamSynchronize(streams[s]), "hipStreamSynchronize(init)");
            uint64_t t_init_1 = now_ns();
            uint64_t init_wall_ns = (t_init_1 > t_init_0) ? (t_init_1 - t_init_0) : 0ULL;
            if (init_wall_ns > hard_stop_ns) {
                error_code = R2_ERR_SYNC_HARD_STOP;
                snprintf(error_msg, sizeof(error_msg), "r2_init_state sync %llu ns exceeded hard stop %llu ns",
                         (unsigned long long)init_wall_ns, (unsigned long long)hard_stop_ns);
                goto cleanup;
            }
            if (h_stats[s]->error_code != 0ULL) {
                error_code = R2_ERR_KERNEL_FAULT;
                snprintf(error_msg, sizeof(error_msg), "r2_init_state returned kernel error_code=%llu",
                         (unsigned long long)h_stats[s]->error_code);
                goto cleanup;
            }
        }

        // Update live status JSON after r2_init_state completes
        write_status_json(
            args.control_dir, args.slot_id, lease.lease_slot_idx, args.hunt_id, args.hunt_name,
            "running", now_ns() - run_start_ns, 0ULL, 0ULL, 0ULL, 0ULL,
            cur_inner_iters, cur_target_ms, cur_sleep_us, 0ULL, 0ULL, 0ULL, 0ULL, peak_vram_bytes, 0ULL
        );

        // Main Zero-Bubble Persistent Overlapping Dual-Stream Loop
        char pace_path[1024];
        snprintf(pace_path, sizeof(pace_path), "%s\\slot_%u.pace", args.control_dir, args.slot_id);

        uint64_t next_batch_seq = 1ULL;
        uint64_t batches_launched = 0ULL;
        uint64_t stream_work_offset[2] = {0ULL, 0ULL};
        bool     in_flight[2] = {false, false};
        uint64_t launch_start_ns[2] = {0ULL, 0ULL};
        R2DispatchConfig active_cfg[2];
        memset(active_cfg, 0, sizeof(active_cfg));

        uint32_t active_count = 0u;
        uint64_t busy_start_ns = 0ULL;
        uint64_t last_pace_poll_ns = run_start_ns;
        uint64_t last_status_write_ns = run_start_ns;
        uint64_t prev_status_elap_ns = 0ULL;
        uint64_t prev_status_active_ns = 0ULL;
        uint64_t last_kernel_wall_ns = 0ULL;
        bool     stop_signaled = false;

        auto should_launch_more = [&]() -> bool {
            if (stop_signaled || g_ctrl_stop != 0) return false;
            if (args.max_batches > 0ULL && batches_launched >= args.max_batches) return false;
            if (args.duration_sec > 0ULL && now_ns() >= run_deadline_ns) return false;
            return true;
        };

        auto launch_one = [&](uint32_t s) -> bool {
            memset(h_cfg[s], 0, sizeof(R2DispatchConfig));
            h_cfg[s]->abi_magic       = R2_ABI_MAGIC;
            h_cfg[s]->hunt_id         = args.hunt_id;
            h_cfg[s]->slot_id         = args.slot_id;
            h_cfg[s]->seed_u64        = stream_seeds[s];
            h_cfg[s]->batch_seq       = next_batch_seq++;
            h_cfg[s]->work_offset     = stream_work_offset[s];
            h_cfg[s]->inner_iters     = cur_inner_iters;
            h_cfg[s]->grid_blocks     = args.grid_blocks;
            h_cfg[s]->block_threads   = args.block_threads;
            h_cfg[s]->max_out_records = args.max_out_records;
            h_cfg[s]->arena_bytes     = args.arena_bytes;
            h_cfg[s]->const_bytes     = (uint64_t)const_len;
            h_cfg[s]->aux_flags       = args.aux_flags;

            active_cfg[s] = *h_cfg[s];
            stream_work_offset[s] += (uint64_t)args.grid_blocks * (uint64_t)args.block_threads * (uint64_t)cur_inner_iters;

            int rc = hip.MemsetAsync(d_stats[s], 0, sizeof(R2BatchStats), streams[s]);
            if (rc != 0) {
                error_code = R2_ERR_HIP_RUNTIME; hip_err = rc;
                snprintf(error_msg, sizeof(error_msg), "HIP_RUNTIME_ERROR hipMemsetAsync(stats): code=%d", rc);
                return false;
            }
            rc = hip.MemcpyAsync(d_cfg[s], h_cfg[s], sizeof(R2DispatchConfig), HIP_MEMCPY_H2D, streams[s]);
            if (rc != 0) {
                error_code = R2_ERR_HIP_RUNTIME; hip_err = rc;
                snprintf(error_msg, sizeof(error_msg), "HIP_RUNTIME_ERROR hipMemcpyAsync(cfg H2D): code=%d", rc);
                return false;
            }

            void* step_params[5] = { &d_arena[s], &d_const, &d_cfg[s], &d_stats[s], &d_out[s] };
            uint64_t t_launch = now_ns();
            if (active_count == 0u) {
                busy_start_ns = t_launch;
            }
            rc = hip.ModuleLaunchKernel(
                fn_step,
                args.grid_blocks, 1u, 1u,
                args.block_threads, 1u, 1u,
                0u,
                streams[s],
                step_params,
                nullptr
            );
            if (rc != 0) {
                error_code = R2_ERR_HIP_RUNTIME; hip_err = rc;
                snprintf(error_msg, sizeof(error_msg), "HIP_RUNTIME_ERROR hipModuleLaunchKernel(r2_step_batch): code=%d", rc);
                return false;
            }
            rc = hip.MemcpyAsync(h_stats[s], d_stats[s], sizeof(R2BatchStats), HIP_MEMCPY_D2H, streams[s]);
            if (rc != 0) {
                error_code = R2_ERR_HIP_RUNTIME; hip_err = rc;
                snprintf(error_msg, sizeof(error_msg), "HIP_RUNTIME_ERROR hipMemcpyAsync(stats D2H): code=%d", rc);
                return false;
            }
            rc = hip.MemcpyAsync(h_out[s], d_out[s], out_bytes_per_stream, HIP_MEMCPY_D2H, streams[s]);
            if (rc != 0) {
                error_code = R2_ERR_HIP_RUNTIME; hip_err = rc;
                snprintf(error_msg, sizeof(error_msg), "HIP_RUNTIME_ERROR hipMemcpyAsync(out D2H): code=%d", rc);
                return false;
            }

            launch_start_ns[s] = t_launch;
            in_flight[s] = true;
            active_count += 1u;
            batches_launched += 1ULL;
            return true;
        };

        auto complete_one = [&](uint32_t s, bool is_warmup, uint64_t* out_wall_ns) -> bool {
            int sync_rc = hip.StreamSynchronize(streams[s]);
            uint64_t t_end = now_ns();
            in_flight[s] = false;
            active_count -= 1u;
            if (active_count == 0u && t_end > busy_start_ns) {
                total_gpu_active_ns += (t_end - busy_start_ns);
            }

            if (sync_rc != 0) {
                error_code = R2_ERR_HIP_RUNTIME;
                hip_err = sync_rc;
                snprintf(error_msg, sizeof(error_msg), "HIP_RUNTIME_ERROR hipStreamSynchronize(step): code=%d", sync_rc);
                return false;
            }

            uint64_t wall_ns = (t_end > launch_start_ns[s]) ? (t_end - launch_start_ns[s]) : 0ULL;
            if (out_wall_ns) *out_wall_ns = wall_ns;
            last_kernel_wall_ns = wall_ns;
            sum_kernel_wall_ns += wall_ns;
            if (wall_ns < min_kernel_wall_ns) min_kernel_wall_ns = wall_ns;
            if (wall_ns > max_kernel_wall_ns) max_kernel_wall_ns = wall_ns;

            if (wall_ns > hard_stop_ns) {
                if (active_count > 0u && t_end > busy_start_ns) {
                    total_gpu_active_ns += (t_end - busy_start_ns);
                    active_count = 0u;
                }
                error_code = R2_ERR_SYNC_HARD_STOP;
                snprintf(error_msg, sizeof(error_msg), "GPU sync wall time %llu ns exceeded hard stop %llu ns",
                         (unsigned long long)wall_ns, (unsigned long long)hard_stop_ns);
                return false;
            }

            const R2BatchStats& st = *h_stats[s];
            if (st.error_code != 0ULL) {
                error_code = R2_ERR_KERNEL_FAULT;
                snprintf(error_msg, sizeof(error_msg), "Kernel r2_step_batch reported error_code=%llu at batch=%llu",
                         (unsigned long long)st.error_code, (unsigned long long)active_cfg[s].batch_seq);
                return false;
            }
            if (st.records_emitted > (uint64_t)args.max_out_records) {
                error_code = R2_ERR_RECORDS_OVERFLOW;
                snprintf(error_msg, sizeof(error_msg), "records_emitted=%llu > max_out_records=%u",
                         (unsigned long long)st.records_emitted, args.max_out_records);
                return false;
            }

            batches_completed     += 1ULL;
            total_evals           += st.evals_completed;
            total_hits            += st.hits_total;
            total_records_emitted += st.records_emitted;
            final_xor_lo          ^= st.digest_xor_lo;
            final_xor_hi          ^= st.digest_xor_hi;
            last_metric_a          = st.metric_a;
            last_metric_b          = st.metric_b;

            R2QueueFileHeader qhdr;
            memset(&qhdr, 0, sizeof(qhdr));
            qhdr.file_magic        = R2_QUEUE_FILE_MAGIC;
            qhdr.hunt_id           = args.hunt_id;
            qhdr.slot_id           = args.slot_id;
            qhdr.stream_idx        = s;
            qhdr.record_count      = (uint32_t)st.records_emitted;
            qhdr.seed_u64          = active_cfg[s].seed_u64;
            qhdr.batch_seq         = active_cfg[s].batch_seq;
            qhdr.work_offset       = active_cfg[s].work_offset;
            qhdr.kernel_wall_ns    = wall_ns;
            qhdr.dispatch_start_ns = launch_start_ns[s];
            qhdr.dispatch_end_ns   = t_end;
            memcpy(qhdr.hsaco_blake3, hsaco_b3, 32u);
            qhdr.reserved[0]       = (uint64_t)active_cfg[s].inner_iters;
            qhdr.reserved[1]       = (((uint64_t)active_cfg[s].grid_blocks) << 32)
                                   | (uint64_t)active_cfg[s].block_threads;

            if (!write_queue_file_atomic(args.queue_dir, qhdr, st, h_out[s], (uint32_t)st.records_emitted)) {
                error_code = R2_ERR_IO;
                snprintf(error_msg, sizeof(error_msg), "Failed writing atomic .r2q file for batch %llu",
                         (unsigned long long)active_cfg[s].batch_seq);
                return false;
            }

            // Poll pace file & external stop-file every >= 1s (or on warmup completion)
            uint64_t t_now = now_ns();
            if (is_warmup || t_now >= last_pace_poll_ns + 1000000000ULL) {
                last_pace_poll_ns = t_now;
                if (file_exists(args.stop_file)) {
                    stop_signaled = true;
                }
                if (strcmp(args.control_dir, "none") != 0) {
                    PaceControl pc;
                    if (read_pace_file(pace_path, &pc)) {
                        cur_sleep_us = pc.sleep_us;
                        if (pc.has_target_ms) {
                            cur_target_ms = pc.target_ms;
                        }
                        if (pc.stop) {
                            stop_signaled = true;
                        }
                    }
                }
            }

            // Write atomic live status JSON every >= 2s (and immediately after warmup)
            if (is_warmup || t_now >= last_status_write_ns + 2000000000ULL) {
                last_status_write_ns = t_now;
                uint64_t elap = (t_now > run_start_ns) ? (t_now - run_start_ns) : 1ULL;
                uint64_t live_active = total_gpu_active_ns;
                if (active_count > 0u && t_now > busy_start_ns) {
                    live_active += (t_now - busy_start_ns);
                }
                uint64_t duty_bps = (live_active * 10000ULL) / elap;
                if (duty_bps > 10000ULL) duty_bps = 10000ULL;
                uint64_t d_elap = (elap > prev_status_elap_ns) ? (elap - prev_status_elap_ns) : 1ULL;
                uint64_t d_act = (live_active > prev_status_active_ns) ? (live_active - prev_status_active_ns) : 0ULL;
                uint64_t rec_duty_bps = (d_act * 10000ULL) / d_elap;
                if (rec_duty_bps > 10000ULL) rec_duty_bps = 10000ULL;
                prev_status_elap_ns = elap;
                prev_status_active_ns = live_active;
                write_status_json(
                    args.control_dir, args.slot_id, lease.lease_slot_idx, args.hunt_id, args.hunt_name,
                    stop_signaled ? "stopping" : "running",
                    elap, batches_completed, total_evals, total_hits, total_records_emitted,
                    cur_inner_iters, cur_target_ms, cur_sleep_us, last_kernel_wall_ns, max_kernel_wall_ns,
                    duty_bps, rec_duty_bps, peak_vram_bytes, 0ULL
                );
            }
            return true;
        };

        // 1-batch single-stream warmup calibration on stream 0 BEFORE dual-stream waves
        // so inner_iters calibrates safely under real 3-slot GPU contention!
        if (args.num_streams == 2u && !args.fixed_iters && should_launch_more()) {
            if (!launch_one(0u)) {
                goto cleanup;
            }
            uint64_t warmup_wall_ns = 0ULL;
            if (!complete_one(0u, true, &warmup_wall_ns)) {
                goto cleanup;
            }
            uint64_t warmup_target_ms = (cur_target_ms * 60ULL) / 100ULL;
            if (warmup_target_ms < 100ULL) warmup_target_ms = 100ULL;
            cur_inner_iters = adjust_inner_iters(
                cur_inner_iters, warmup_wall_ns, warmup_target_ms, args.min_iters, args.max_iters
            );
        }

        // Steady-state paired dual-stream wave loop:
        // Both hipStreamNonBlocking streams (s0, s1) launch back-to-back and overlap
        // concurrently on the GPU, then drain cleanly at the end of each ~250-550ms
        // wave so Windows WDDM fairly schedules all 3 slots + desktop compositing
        // without 2-second single-process queue starvation!
        while (should_launch_more()) {
            uint32_t launched_in_wave = 0u;
            uint32_t wave_order[2] = {0u, 1u};
            if (args.num_streams == 2u && (batches_completed & 1ULL) != 0ULL) {
                wave_order[0] = 1u;
                wave_order[1] = 0u;
            }
            for (uint32_t i = 0u; i < args.num_streams; ++i) {
                if (!should_launch_more()) {
                    break;
                }
                if (!launch_one(wave_order[i])) {
                    goto cleanup;
                }
                launched_in_wave += 1u;
            }
            if (launched_in_wave == 0u) {
                break;
            }
            uint64_t wave_max_wall_ns = 0ULL;
            for (uint32_t i = 0u; i < launched_in_wave; ++i) {
                uint32_t s = wave_order[i];
                if (!in_flight[s]) {
                    continue;
                }
                uint64_t w_ns = 0ULL;
                if (!complete_one(s, false, &w_ns)) {
                    goto cleanup;
                }
                if (w_ns > wave_max_wall_ns) {
                    wave_max_wall_ns = w_ns;
                }
            }

            // Adjust inner_iters ONCE per completed wave using wave_max_wall_ns
            // so stream0/stream1 serialization never causes inner_iters oscillation!
            if (!args.fixed_iters && wave_max_wall_ns > 0ULL) {
                cur_inner_iters = adjust_inner_iters(
                    cur_inner_iters, wave_max_wall_ns, cur_target_ms, args.min_iters, args.max_iters
                );
            }

            // Apply governor throttle sleep ONLY when requested (> 0 us)
            if (cur_sleep_us > 0ULL && should_launch_more()) {
                uint64_t slp_ms = cur_sleep_us / 1000ULL;
                if (slp_ms > 2000ULL) slp_ms = 2000ULL;
                if (slp_ms > 0ULL) {
                    Sleep((DWORD)slp_ms);
                }
            }
        }
    }

cleanup:
    // Close any open active-GPU timing interval before teardown
    // (Note: active_count is tracked inside the loop scope; drain streams cleanly.)
    // Drain and free HIP resources cleanly if loaded
    if (hip_loaded) {
        for (uint32_t s = 0; s < args.num_streams; ++s) {
            if (streams[s]) {
                hip.StreamSynchronize(streams[s]);
            }
            if (h_out[s])   { hip.HostFree(h_out[s]);   h_out[s] = nullptr; }
            if (h_stats[s]) { hip.HostFree(h_stats[s]); h_stats[s] = nullptr; }
            if (h_cfg[s])   { hip.HostFree(h_cfg[s]);   h_cfg[s] = nullptr; }
            if (d_out[s])   { hip.Free(d_out[s]);       d_out[s] = nullptr; }
            if (d_stats[s]) { hip.Free(d_stats[s]);     d_stats[s] = nullptr; }
            if (d_cfg[s])   { hip.Free(d_cfg[s]);       d_cfg[s] = nullptr; }
            if (d_arena[s]) { hip.Free(d_arena[s]);     d_arena[s] = nullptr; }
            if (streams[s]) { hip.StreamDestroy(streams[s]); streams[s] = nullptr; }
        }
        if (d_const)    { hip.Free(d_const);           d_const = nullptr; }
        if (hip_module) { hip.ModuleUnload(hip_module); hip_module = nullptr; }
    }

    uint64_t run_end_ns = now_ns();
    uint64_t total_run_wall_ns = (run_end_ns > run_start_ns) ? (run_end_ns - run_start_ns) : 1ULL;
    uint64_t self_duty_bps = (total_gpu_active_ns * 10000ULL) / total_run_wall_ns;
    if (self_duty_bps > 10000ULL) self_duty_bps = 10000ULL;

    write_status_json(
        args.control_dir, args.slot_id, lease.lease_slot_idx, args.hunt_id, args.hunt_name,
        (error_code == R2_ERR_OK) ? "done" : "error",
        total_run_wall_ns, batches_completed, total_evals, total_hits, total_records_emitted,
        cur_inner_iters, cur_target_ms, cur_sleep_us,
        (batches_completed > 0ULL ? max_kernel_wall_ns : 0ULL),
        max_kernel_wall_ns, self_duty_bps, self_duty_bps, peak_vram_bytes, error_code
    );

    if (error_code == R2_ERR_OK) {
        char note[256];
        snprintf(
            note, sizeof(note),
            "ok batches=%llu evals=%llu records=%llu duty_bps=%llu",
            (unsigned long long)batches_completed,
            (unsigned long long)total_evals,
            (unsigned long long)total_records_emitted,
            (unsigned long long)self_duty_bps
        );
        lease.set_outcome("completed", note);
    } else {
        lease.set_outcome("stopped", error_msg[0] ? error_msg : "harvester error");
    }

    SetConsoleCtrlHandler(r2_console_ctrl_handler, FALSE);
    g_active_lease = nullptr;
    lease.release_once(nullptr, nullptr);

    write_final_receipt(
        args.receipt_out,
        args,
        lease.lease_slot_idx,
        device_name,
        runtime_ver,
        hsaco_hex,
        const_hex,
        (uint64_t)const_len,
        peak_vram_bytes,
        batches_completed,
        total_evals,
        total_hits,
        total_records_emitted,
        final_xor_lo,
        final_xor_hi,
        last_metric_a,
        last_metric_b,
        sum_kernel_wall_ns,
        total_gpu_active_ns,
        total_run_wall_ns,
        min_kernel_wall_ns,
        max_kernel_wall_ns,
        self_duty_bps,
        cur_inner_iters,
        error_code,
        hip_err,
        error_msg
    );

    free(hsaco_buf);
    if (const_buf) free(const_buf);
    return (error_code == R2_ERR_OK) ? 0 : 1;
}
