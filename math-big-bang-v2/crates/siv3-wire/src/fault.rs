//! Crash-fault injection hooks.
//!
//! Set `SIV3_WIRE_FAULT=<point>` or `<point>@<n>` in the environment of a process: the n-th hit
//! (default 1) of the named fault point terminates the process with `TerminateProcess` (exit
//! code [`FAULT_EXIT`]) after optionally leaving a torn partial write behind. When the variable is
//! unset every hook is a single relaxed atomic load.

use crate::sys;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

pub const FAULT_EXIT: u32 = 217;
pub const ENV_VAR: &str = "SIV3_WIRE_FAULT";

static CONFIG: OnceLock<Option<(String, u64)>> = OnceLock::new();
static HITS: AtomicU64 = AtomicU64::new(0);

fn config() -> &'static Option<(String, u64)> {
    CONFIG.get_or_init(|| {
        let v = std::env::var(ENV_VAR).ok()?;
        match v.split_once('@') {
            Some((name, n)) => Some((name.to_string(), n.parse().unwrap_or(1))),
            None => Some((v, 1)),
        }
    })
}

/// True exactly when this is the hit that must fire for `name`.
pub fn fires(name: &str) -> bool {
    match config() {
        Some((n, nth)) if n == name => HITS.fetch_add(1, Ordering::SeqCst) + 1 == *nth,
        _ => false,
    }
}

/// Terminates the process now (TerminateProcess semantics).
pub fn die() -> ! {
    sys::terminate_self(FAULT_EXIT)
}

/// Fault point with no torn write: dies when it fires.
pub fn point(name: &str) {
    if fires(name) {
        die();
    }
}
