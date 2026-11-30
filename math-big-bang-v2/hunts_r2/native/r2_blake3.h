#ifndef R2_BLAKE3_H_INCLUDED
#define R2_BLAKE3_H_INCLUDED

// ============================================================================
// Pure-Integer Official BLAKE3-256 Implementation (Header-Only C++17)
// ============================================================================
// Matches `gpu_runtime.py` and `verify_v3.py` bit-for-bit across all modes:
//   * Unkeyed hash (`r2_blake3_hash`)
//   * Keyed MAC    (`r2_blake3_keyed_hash`)
//   * Derive key   (`r2_blake3_derive_key`)
//   * Streaming    (`R2Blake3Hasher`)
// Strictly ZERO floating-point types, ops, or headers.
// ============================================================================

#include <stddef.h>
#include <stdint.h>
#include <string.h>

namespace r2_b3 {

static constexpr uint32_t BLOCK_LEN = 64u;
static constexpr uint32_t CHUNK_LEN = 1024u;
static constexpr uint32_t OUT_LEN   = 32u;

static constexpr uint32_t FLAG_CHUNK_START        = 1u << 0;
static constexpr uint32_t FLAG_CHUNK_END          = 1u << 1;
static constexpr uint32_t FLAG_PARENT             = 1u << 2;
static constexpr uint32_t FLAG_ROOT               = 1u << 3;
static constexpr uint32_t FLAG_KEYED_HASH         = 1u << 4;
static constexpr uint32_t FLAG_DERIVE_KEY_CONTEXT = 1u << 5;
static constexpr uint32_t FLAG_DERIVE_KEY_MATERIAL = 1u << 6;

static constexpr uint32_t IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

static constexpr uint8_t MSG_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static inline uint32_t load_le32(const uint8_t* p) {
    return ((uint32_t)p[0])
         | (((uint32_t)p[1]) << 8)
         | (((uint32_t)p[2]) << 16)
         | (((uint32_t)p[3]) << 24);
}

static inline void store_le32(uint8_t* p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline void g_fn(
    uint32_t state[16],
    uint32_t a,
    uint32_t b,
    uint32_t c,
    uint32_t d,
    uint32_t mx,
    uint32_t my
) {
    state[a] = state[a] + state[b] + mx;
    state[d] = rotr32(state[d] ^ state[a], 16u);
    state[c] = state[c] + state[d];
    state[b] = rotr32(state[b] ^ state[c], 12u);
    state[a] = state[a] + state[b] + my;
    state[d] = rotr32(state[d] ^ state[a], 8u);
    state[c] = state[c] + state[d];
    state[b] = rotr32(state[b] ^ state[c], 7u);
}

static inline void round_fn(uint32_t state[16], const uint32_t m[16]) {
    g_fn(state, 0, 4, 8, 12, m[0], m[1]);
    g_fn(state, 1, 5, 9, 13, m[2], m[3]);
    g_fn(state, 2, 6, 10, 14, m[4], m[5]);
    g_fn(state, 3, 7, 11, 15, m[6], m[7]);
    g_fn(state, 0, 5, 10, 15, m[8], m[9]);
    g_fn(state, 1, 6, 11, 12, m[10], m[11]);
    g_fn(state, 2, 7, 8, 13, m[12], m[13]);
    g_fn(state, 3, 4, 9, 14, m[14], m[15]);
}

static inline void permute(uint32_t m[16]) {
    uint32_t tmp[16];
    for (uint32_t i = 0; i < 16u; ++i) {
        tmp[i] = m[MSG_PERM[i]];
    }
    memcpy(m, tmp, sizeof(tmp));
}

static inline void compress(
    const uint32_t cv[8],
    const uint32_t block_words[16],
    uint64_t counter,
    uint32_t block_len,
    uint32_t flags,
    uint32_t out[16]
) {
    uint32_t state[16];
    for (uint32_t i = 0; i < 8u; ++i) {
        state[i] = cv[i];
    }
    state[8]  = IV[0];
    state[9]  = IV[1];
    state[10] = IV[2];
    state[11] = IV[3];
    state[12] = (uint32_t)(counter & 0xFFFFFFFFULL);
    state[13] = (uint32_t)((counter >> 32) & 0xFFFFFFFFULL);
    state[14] = block_len;
    state[15] = flags;

    uint32_t m[16];
    memcpy(m, block_words, sizeof(m));

    round_fn(state, m);
    for (uint32_t r = 0; r < 6u; ++r) {
        permute(m);
        round_fn(state, m);
    }

    for (uint32_t i = 0; i < 8u; ++i) {
        out[i]     = state[i] ^ state[i + 8u];
        out[i + 8] = state[i + 8u] ^ cv[i];
    }
}

struct Output {
    uint32_t input_cv[8];
    uint32_t block_words[16];
    uint64_t counter;
    uint32_t block_len;
    uint32_t flags;

    inline void chaining_value(uint32_t out_cv[8]) const {
        uint32_t full[16];
        compress(input_cv, block_words, counter, block_len, flags, full);
        memcpy(out_cv, full, 8u * sizeof(uint32_t));
    }

    inline void root_output_bytes(uint8_t* out, size_t out_len) const {
        uint64_t out_block_counter = 0;
        size_t pos = 0;
        while (pos < out_len) {
            uint32_t words[16];
            compress(input_cv, block_words, out_block_counter, block_len, flags | FLAG_ROOT, words);
            uint8_t blk[64];
            for (uint32_t i = 0; i < 16u; ++i) {
                store_le32(blk + (i * 4u), words[i]);
            }
            size_t rem = out_len - pos;
            size_t take = (rem < 64u) ? rem : 64u;
            memcpy(out + pos, blk, take);
            pos += take;
            out_block_counter += 1u;
        }
    }
};

struct ChunkState {
    uint32_t cv[8];
    uint64_t chunk_counter;
    uint8_t  buf[BLOCK_LEN];
    uint8_t  buf_len;
    uint8_t  blocks_compressed;
    uint32_t flags;

    inline void init(const uint32_t key_words[8], uint64_t counter, uint32_t f) {
        memcpy(cv, key_words, 8u * sizeof(uint32_t));
        chunk_counter = counter;
        memset(buf, 0, sizeof(buf));
        buf_len = 0;
        blocks_compressed = 0;
        flags = f;
    }

    inline uint32_t length() const {
        return ((uint32_t)blocks_compressed * BLOCK_LEN) + (uint32_t)buf_len;
    }

    inline uint32_t start_flag() const {
        return (blocks_compressed == 0u) ? FLAG_CHUNK_START : 0u;
    }

    inline void update(const uint8_t* data, size_t len) {
        size_t pos = 0;
        while (pos < len) {
            if (buf_len == BLOCK_LEN) {
                uint32_t bw[16];
                for (uint32_t i = 0; i < 16u; ++i) {
                    bw[i] = load_le32(buf + (i * 4u));
                }
                uint32_t full[16];
                compress(cv, bw, chunk_counter, BLOCK_LEN, flags | start_flag(), full);
                memcpy(cv, full, 8u * sizeof(uint32_t));
                blocks_compressed += 1u;
                buf_len = 0;
            }
            size_t want = (size_t)BLOCK_LEN - (size_t)buf_len;
            size_t rem = len - pos;
            size_t take = (want < rem) ? want : rem;
            memcpy(buf + buf_len, data + pos, take);
            buf_len = (uint8_t)(buf_len + take);
            pos += take;
        }
    }

    inline Output output() const {
        Output out;
        memcpy(out.input_cv, cv, 8u * sizeof(uint32_t));
        uint8_t padded[BLOCK_LEN];
        memset(padded, 0, sizeof(padded));
        if (buf_len > 0u) {
            memcpy(padded, buf, buf_len);
        }
        for (uint32_t i = 0; i < 16u; ++i) {
            out.block_words[i] = load_le32(padded + (i * 4u));
        }
        out.counter = chunk_counter;
        out.block_len = (uint32_t)buf_len;
        out.flags = flags | start_flag() | FLAG_CHUNK_END;
        return out;
    }
};

static inline Output parent_output(
    const uint32_t left_cv[8],
    const uint32_t right_cv[8],
    const uint32_t key_words[8],
    uint32_t flags
) {
    Output out;
    memcpy(out.input_cv, key_words, 8u * sizeof(uint32_t));
    for (uint32_t i = 0; i < 8u; ++i) {
        out.block_words[i]      = left_cv[i];
        out.block_words[i + 8u] = right_cv[i];
    }
    out.counter = 0;
    out.block_len = BLOCK_LEN;
    out.flags = FLAG_PARENT | flags;
    return out;
}

class Hasher {
public:
    ChunkState chunk;
    uint32_t   key_words[8];
    uint32_t   cv_stack[54][8];
    uint8_t    cv_stack_len;
    uint32_t   flags;

    inline void init_internal(const uint32_t kw[8], uint32_t f) {
        memcpy(key_words, kw, 8u * sizeof(uint32_t));
        flags = f;
        cv_stack_len = 0;
        chunk.init(key_words, 0, flags);
    }

    inline void init() {
        init_internal(IV, 0u);
    }

    inline void init_keyed(const uint8_t key[32]) {
        uint32_t kw[8];
        for (uint32_t i = 0; i < 8u; ++i) {
            kw[i] = load_le32(key + (i * 4u));
        }
        init_internal(kw, FLAG_KEYED_HASH);
    }

    inline void init_derive_key(const char* context, size_t ctx_len) {
        Hasher ctx_h;
        ctx_h.init_internal(IV, FLAG_DERIVE_KEY_CONTEXT);
        ctx_h.update(reinterpret_cast<const uint8_t*>(context), ctx_len);
        uint8_t ctx_key[32];
        ctx_h.finalize(ctx_key, 32u);
        uint32_t kw[8];
        for (uint32_t i = 0; i < 8u; ++i) {
            kw[i] = load_le32(ctx_key + (i * 4u));
        }
        init_internal(kw, FLAG_DERIVE_KEY_MATERIAL);
    }

    inline void add_chunk_chaining_value(uint32_t new_cv[8], uint64_t total_chunks) {
        uint64_t tc = total_chunks;
        while ((tc & 1ULL) == 0ULL) {
            cv_stack_len -= 1u;
            Output p = parent_output(cv_stack[cv_stack_len], new_cv, key_words, flags);
            p.chaining_value(new_cv);
            tc >>= 1u;
        }
        memcpy(cv_stack[cv_stack_len], new_cv, 8u * sizeof(uint32_t));
        cv_stack_len += 1u;
    }

    inline void update(const uint8_t* data, size_t len) {
        size_t pos = 0;
        while (pos < len) {
            if (chunk.length() == CHUNK_LEN) {
                uint32_t chunk_cv[8];
                chunk.output().chaining_value(chunk_cv);
                uint64_t total_chunks = chunk.chunk_counter + 1ULL;
                add_chunk_chaining_value(chunk_cv, total_chunks);
                chunk.init(key_words, total_chunks, flags);
            }
            size_t want = (size_t)CHUNK_LEN - (size_t)chunk.length();
            size_t rem = len - pos;
            size_t take = (want < rem) ? want : rem;
            chunk.update(data + pos, take);
            pos += take;
        }
    }

    inline void finalize(uint8_t* out, size_t out_len = 32u) const {
        Output output = chunk.output();
        uint8_t parent_idx = cv_stack_len;
        while (parent_idx > 0u) {
            parent_idx -= 1u;
            uint32_t right_cv[8];
            output.chaining_value(right_cv);
            output = parent_output(cv_stack[parent_idx], right_cv, key_words, flags);
        }
        output.root_output_bytes(out, out_len);
    }
};

} // namespace r2_b3

static inline void r2_blake3_hash(const uint8_t* data, size_t len, uint8_t out[32]) {
    r2_b3::Hasher h;
    h.init();
    if (len > 0u) {
        h.update(data, len);
    }
    h.finalize(out, 32u);
}

static inline void r2_blake3_keyed_hash(
    const uint8_t key[32],
    const uint8_t* data,
    size_t len,
    uint8_t out[32]
) {
    r2_b3::Hasher h;
    h.init_keyed(key);
    if (len > 0u) {
        h.update(data, len);
    }
    h.finalize(out, 32u);
}

static inline void r2_blake3_derive_key(
    const char* context,
    size_t ctx_len,
    const uint8_t* data,
    size_t len,
    uint8_t out[32]
) {
    r2_b3::Hasher h;
    h.init_derive_key(context, ctx_len);
    if (len > 0u) {
        h.update(data, len);
    }
    h.finalize(out, 32u);
}

static inline void r2_blake3_to_hex(const uint8_t digest[32], char hex_out[65]) {
    static const char HEX[17] = "0123456789abcdef";
    for (uint32_t i = 0; i < 32u; ++i) {
        hex_out[i * 2u]      = HEX[(digest[i] >> 4) & 0x0Fu];
        hex_out[i * 2u + 1u] = HEX[digest[i] & 0x0Fu];
    }
    hex_out[64] = '\0';
}

#endif // R2_BLAKE3_H_INCLUDED
