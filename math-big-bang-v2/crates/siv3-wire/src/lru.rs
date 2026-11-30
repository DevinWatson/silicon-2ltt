//! Bounded LRU cache (default capacity: 64 MiB of caller-declared entry weight).

use crate::Cid;
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

pub const AST_CACHE_BYTES: u64 = 64 * 1024 * 1024;

struct Entry<V> {
    val: Arc<V>,
    weight: u64,
    tick: u64,
}

/// LRU keyed by 32-byte CIDs with a total-weight bound. Entries heavier than the whole
/// capacity are never cached. All operations are `O(log n)`.
pub struct LruCache<V> {
    cap: u64,
    used: u64,
    tick: u64,
    map: HashMap<Cid, Entry<V>>,
    order: BTreeMap<u64, Cid>,
}

impl<V> LruCache<V> {
    pub fn new(capacity_bytes: u64) -> Self {
        LruCache {
            cap: capacity_bytes,
            used: 0,
            tick: 0,
            map: HashMap::new(),
            order: BTreeMap::new(),
        }
    }

    pub fn capacity(&self) -> u64 {
        self.cap
    }

    pub fn used(&self) -> u64 {
        self.used
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    pub fn get(&mut self, k: &Cid) -> Option<Arc<V>> {
        let e = self.map.get_mut(k)?;
        self.order.remove(&e.tick);
        self.tick += 1;
        e.tick = self.tick;
        self.order.insert(self.tick, *k);
        Some(e.val.clone())
    }

    pub fn contains(&self, k: &Cid) -> bool {
        self.map.contains_key(k)
    }

    /// Inserts `v` with the given weight; evicts least-recently-used entries until it fits.
    /// Returns false (and caches nothing) if `weight > capacity`.
    pub fn insert(&mut self, k: Cid, v: Arc<V>, weight: u64) -> bool {
        self.remove(&k);
        if weight > self.cap {
            return false;
        }
        while self.used + weight > self.cap {
            let Some((&t, &victim)) = self.order.iter().next() else {
                break;
            };
            self.order.remove(&t);
            if let Some(e) = self.map.remove(&victim) {
                self.used -= e.weight;
            }
        }
        self.tick += 1;
        self.order.insert(self.tick, k);
        self.map.insert(
            k,
            Entry {
                val: v,
                weight,
                tick: self.tick,
            },
        );
        self.used += weight;
        true
    }

    pub fn remove(&mut self, k: &Cid) -> Option<Arc<V>> {
        let e = self.map.remove(k)?;
        self.order.remove(&e.tick);
        self.used -= e.weight;
        Some(e.val)
    }
}

/// The 64 MB AST cache: parsed/decoded slab bytes keyed by `content_merkle_root`.
pub struct AstCache(pub LruCache<Vec<u8>>);

impl Default for AstCache {
    fn default() -> Self {
        AstCache::new()
    }
}

impl AstCache {
    pub fn new() -> Self {
        AstCache(LruCache::new(AST_CACHE_BYTES))
    }

    pub fn get(&mut self, cid: &Cid) -> Option<Arc<Vec<u8>>> {
        self.0.get(cid)
    }

    pub fn put(&mut self, cid: Cid, bytes: Vec<u8>) -> Arc<Vec<u8>> {
        let w = bytes.len() as u64;
        let a = Arc::new(bytes);
        self.0.insert(cid, a.clone(), w);
        a
    }

    /// Cache-through read from the CAS (verifying bit-rot on a miss).
    pub fn load(
        &mut self,
        root: &std::path::Path,
        cid: &Cid,
    ) -> Result<Arc<Vec<u8>>, crate::WireError> {
        if let Some(a) = self.get(cid) {
            return Ok(a);
        }
        let b = crate::cas::get(root, cid)?;
        Ok(self.put(*cid, b))
    }
}
