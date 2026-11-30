//! Ring-2 product-semilattice CRDT, refutation lock, cross-caps `CONFLICT_TRIPWIRE`, and the
//! bounded pending-dep quarantine queue (SLIR-v3 §8.2–§8.3).
//!
//! # Deviation note (spec §8.3, "join after masking")
//! Storing only `best_proved = min(rank, cost, proof_cid)` over *unmasked* witnesses is not
//! associative once revocations race with witnesses: `join(join(a, b), revoke) ≠ join(a,
//! join(b, revoke))` when the lowest-rank witness `a` is later revoked and the runner-up `b` was
//! already discarded. To keep the spec's observable behaviour (`effective projection =
//! min over witnesses with tcb_epoch > max_revoked_epoch`) *and* strong eventual consistency,
//! [`ClaimState`] keeps the best witness **per `tcb_epoch`** (a pointwise-`min` map, pruned by
//! `max_revoked_epoch`). [`ClaimState::project`] yields exactly the spec's triple.

use crate::{Cid, WireError, cas, hex32};
use siv3_kernel::blake3;
use std::cmp::Ordering;
use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};

pub const MAX_QUARANTINE: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ProofWitness {
    pub tcb_epoch: u16,
    pub rank: u32,
    pub cost: u64,
    pub proof_cid: Cid,
    pub slab_cid: Cid,
}

impl ProofWitness {
    /// `min_by(rank, cost, proof_cid)`, extended with `(slab_cid, tcb_epoch)` for totality.
    pub fn order(&self, o: &ProofWitness) -> Ordering {
        (
            self.rank,
            self.cost,
            self.proof_cid,
            self.slab_cid,
            self.tcb_epoch,
        )
            .cmp(&(o.rank, o.cost, o.proof_cid, o.slab_cid, o.tcb_epoch))
    }
}

fn min_opt(a: Option<ProofWitness>, b: Option<ProofWitness>) -> Option<ProofWitness> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if y.order(&x) == Ordering::Less { y } else { x }),
        (x, None) => x,
        (None, y) => y,
    }
}

/// Spec triple.
pub type Projection = (u16, Option<ProofWitness>, Option<ProofWitness>);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClaimState {
    pub max_revoked_epoch: u16,
    proved: BTreeMap<u16, ProofWitness>,
    refuted: BTreeMap<u16, ProofWitness>,
}

fn join_map(dst: &mut BTreeMap<u16, ProofWitness>, src: &BTreeMap<u16, ProofWitness>) {
    for (e, w) in src {
        match dst.get(e) {
            Some(x) if x.order(w) != Ordering::Greater => {}
            _ => {
                dst.insert(*e, *w);
            }
        }
    }
}

impl ClaimState {
    fn prune(&mut self, global: u16) {
        let m = self.max_revoked_epoch.max(global);
        self.proved.retain(|e, _| *e > m);
        self.refuted.retain(|e, _| *e > m);
    }

    pub fn join(&mut self, o: &ClaimState) {
        self.max_revoked_epoch = self.max_revoked_epoch.max(o.max_revoked_epoch);
        join_map(&mut self.proved, &o.proved);
        join_map(&mut self.refuted, &o.refuted);
        self.prune(0);
    }

    pub fn add_proved(&mut self, w: ProofWitness) {
        join_map(&mut self.proved, &BTreeMap::from([(w.tcb_epoch, w)]));
        self.prune(0);
    }

    pub fn add_refuted(&mut self, w: ProofWitness) {
        join_map(&mut self.refuted, &BTreeMap::from([(w.tcb_epoch, w)]));
        self.prune(0);
    }

    pub fn revoke(&mut self, epoch: u16) {
        self.max_revoked_epoch = self.max_revoked_epoch.max(epoch);
        self.prune(0);
    }

    fn eff(map: &BTreeMap<u16, ProofWitness>, m: u16) -> Option<ProofWitness> {
        map.iter()
            .filter(|(e, _)| **e > m)
            .fold(None, |a, (_, w)| min_opt(a, Some(*w)))
    }

    /// Effective projection with a store-wide revocation floor.
    pub fn project_with(&self, global: u16) -> Projection {
        let m = self.max_revoked_epoch.max(global);
        (m, Self::eff(&self.proved, m), Self::eff(&self.refuted, m))
    }

    pub fn project(&self) -> Projection {
        self.project_with(0)
    }
}

// ------------------------------------------------------------------------------------------
// CIDs and the refutation lock
// ------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClaimMeta {
    pub caps: u64,
    pub axiom_mask: u64,
    pub univ_arity: u16,
    pub type_hash: Cid,
}

/// `ClaimCID = derive("SLIR3:THM", caps:u64 || axiom_mask:u64 || univ_arity:u16 || canon_hash(type))`.
pub fn claim_cid(m: &ClaimMeta) -> Cid {
    let mut p = Vec::with_capacity(50);
    p.extend_from_slice(&m.caps.to_le_bytes());
    p.extend_from_slice(&m.axiom_mask.to_le_bytes());
    p.extend_from_slice(&m.univ_arity.to_le_bytes());
    p.extend_from_slice(&m.type_hash);
    blake3::derive("SLIR3:THM", &p)
}

/// `proof_cid = derive("SLIR3:PROOF", ClaimCID || rank:u32 || canon_hash(body_root))`.
pub fn proof_cid(claim: &Cid, rank: u32, body_hash: &Cid) -> Cid {
    let mut p = Vec::with_capacity(68);
    p.extend_from_slice(claim);
    p.extend_from_slice(&rank.to_le_bytes());
    p.extend_from_slice(body_hash);
    blake3::derive("SLIR3:PROOF", &p)
}

/// Syntactic shape of a refuting item `R` as read off its Zone-A `type_root` by the caller:
/// `type_root = OP_PI(A', Empty)` with `canon_hash(A') = a_prime_hash`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefutationShape {
    pub caps: u64,
    pub axiom_mask: u64,
    pub univ_arity: u16,
    pub a_prime_hash: Cid,
    /// `type_root` is `OP_PI(_, Empty)` where `Empty` is `OP_EMPTY` or the inline `11`-tag.
    pub is_pi_empty: bool,
}

/// §8.3 item 4: the claim `A` that `R` may refute, or `None` if the lock rejects `R`.
pub fn refutation_target(r: &RefutationShape) -> Option<ClaimMeta> {
    r.is_pi_empty.then_some(ClaimMeta {
        caps: r.caps,
        axiom_mask: r.axiom_mask,
        univ_arity: r.univ_arity,
        type_hash: r.a_prime_hash,
    })
}

/// Exact lock check against a given claim `A`.
pub fn refutation_lock_ok(r: &RefutationShape, a: &ClaimMeta) -> bool {
    r.is_pi_empty
        && r.a_prime_hash == a.type_hash
        && r.caps == a.caps
        && r.axiom_mask == a.axiom_mask
        && r.univ_arity == a.univ_arity
}

/// Payload of a WAL `CRDT_PROMOTE` record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PromoteRecord {
    pub claim: Cid,
    pub refuted: bool,
    pub witness: ProofWitness,
}

impl PromoteRecord {
    pub const LEN: usize = 32 + 32 + 1 + 2 + 4 + 8 + 32;

    /// `slab_cid || claim || kind || tcb_epoch || rank || cost || proof_cid`.
    pub fn encode(&self) -> Vec<u8> {
        let w = &self.witness;
        let mut v = Vec::with_capacity(Self::LEN);
        v.extend_from_slice(&w.slab_cid);
        v.extend_from_slice(&self.claim);
        v.push(self.refuted as u8);
        v.extend_from_slice(&w.tcb_epoch.to_le_bytes());
        v.extend_from_slice(&w.rank.to_le_bytes());
        v.extend_from_slice(&w.cost.to_le_bytes());
        v.extend_from_slice(&w.proof_cid);
        v
    }

    pub fn decode(b: &[u8]) -> Option<PromoteRecord> {
        if b.len() != Self::LEN || b[64] > 1 {
            return None;
        }
        let c = |o: usize| {
            let mut a = [0u8; 32];
            a.copy_from_slice(&b[o..o + 32]);
            a
        };
        Some(PromoteRecord {
            claim: c(32),
            refuted: b[64] == 1,
            witness: ProofWitness {
                tcb_epoch: u16::from_le_bytes([b[65], b[66]]),
                rank: u32::from_le_bytes([b[67], b[68], b[69], b[70]]),
                cost: u64::from_le_bytes(b[71..79].try_into().ok()?),
                proof_cid: c(79),
                slab_cid: c(0),
            },
        })
    }
}

// ------------------------------------------------------------------------------------------
// Replica
// ------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Thm = 1,
    Def = 2,
}

/// An `ImportSig` dependency of a slab: needs an exactly matching verified entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dep {
    pub cid: Cid,
    pub caps: u64,
    pub axiom_mask: u64,
    pub kind: Kind,
    pub max_rank: u32,
}

/// A locally verified item that becomes available as a dependency.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verified {
    pub caps: u64,
    pub axiom_mask: u64,
    pub kind: Kind,
    pub certified_rank: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedItem {
    pub cid: Cid,
    pub v: Verified,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Promotion {
    Proved {
        meta: ClaimMeta,
        witness: ProofWitness,
    },
    Refuted {
        meta: ClaimMeta,
        witness: ProofWitness,
        shape: RefutationShape,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Slab {
    pub slab_cid: Cid,
    pub deps: Vec<Dep>,
    pub items: Vec<VerifiedItem>,
    pub promotions: Vec<Promotion>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    Admit(Slab),
    Revoke(u16),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Applied,
    Quarantined,
    /// Quarantine overflowed and the oldest slab was dropped (gossip will resend it).
    QuarantinedEvicted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConflictKind {
    SameClaim,
    CrossCaps,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conflict {
    pub kind: ConflictKind,
    pub proved_claim: Cid,
    pub refuted_claim: Cid,
    pub proved: ProofWitness,
    pub refuted: ProofWitness,
    pub type_hash: Cid,
    pub univ_arity: u16,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClaimEntry {
    pub meta: Option<ClaimMeta>,
    pub state: ClaimState,
}

/// The convergent (replicated) part of a replica.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CrdtState {
    /// Store-wide `tcb_epoch` revocation floor (max-register).
    pub revoked: u16,
    pub claims: BTreeMap<Cid, ClaimEntry>,
    pub verified: BTreeMap<Cid, Verified>,
}

#[derive(Clone, Debug, Default)]
pub struct Replica {
    pub state: CrdtState,
    quarantine: VecDeque<Slab>,
    /// Promotions rejected by the syntactic refutation lock (never mutate state).
    pub lock_rejections: u64,
}

fn comparable(a: &ClaimMeta, b: &ClaimMeta) -> bool {
    (a.caps & !b.caps == 0 && a.axiom_mask & !b.axiom_mask == 0)
        || (b.caps & !a.caps == 0 && b.axiom_mask & !a.axiom_mask == 0)
}

fn join_verified(dst: &mut BTreeMap<Cid, Verified>, cid: Cid, v: Verified) {
    match dst.get(&cid) {
        Some(x)
            if (x.certified_rank, x.kind, x.caps, x.axiom_mask)
                <= (v.certified_rank, v.kind, v.caps, v.axiom_mask) => {}
        _ => {
            dst.insert(cid, v);
        }
    }
}

impl CrdtState {
    fn normalize(&mut self) {
        let g = self.revoked;
        for e in self.claims.values_mut() {
            e.state.prune(g);
        }
    }

    pub fn revoke(&mut self, e: u16) {
        self.revoked = self.revoked.max(e);
        self.normalize();
    }

    fn promote(&mut self, meta: &ClaimMeta, w: ProofWitness, refuted: bool) {
        let cid = claim_cid(meta);
        let ent = self.claims.entry(cid).or_default();
        ent.meta = Some(ent.meta.map_or(*meta, |m| m.min(*meta)));
        if refuted {
            ent.state.add_refuted(w);
        } else {
            ent.state.add_proved(w);
        }
        ent.state.prune(self.revoked);
    }

    /// State-based join (commutative, associative, idempotent).
    pub fn join(&mut self, o: &CrdtState) {
        self.revoked = self.revoked.max(o.revoked);
        for (c, e) in &o.claims {
            let me = self.claims.entry(*c).or_default();
            me.meta = match (me.meta, e.meta) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            };
            me.state.join(&e.state);
        }
        for (c, v) in &o.verified {
            join_verified(&mut self.verified, *c, *v);
        }
        self.normalize();
    }

    /// Effective projection of one claim (`None` if the claim is unknown).
    pub fn project(&self, claim: &Cid) -> Option<Projection> {
        self.claims
            .get(claim)
            .map(|e| e.state.project_with(self.revoked))
    }

    /// Canonical digest of the whole replicated state (for convergence checks).
    pub fn digest(&self) -> Cid {
        let mut h = blake3::Hasher::new_derive("SLIR3:CRDT-STATE");
        h.update(&self.revoked.to_le_bytes());
        h.update(&(self.claims.len() as u64).to_le_bytes());
        let wit = |h: &mut blake3::Hasher, w: &ProofWitness| {
            h.update(&w.tcb_epoch.to_le_bytes());
            h.update(&w.rank.to_le_bytes());
            h.update(&w.cost.to_le_bytes());
            h.update(&w.proof_cid);
            h.update(&w.slab_cid);
        };
        for (c, e) in &self.claims {
            h.update(c);
            match &e.meta {
                Some(m) => {
                    h.update(&[1]);
                    h.update(&m.caps.to_le_bytes());
                    h.update(&m.axiom_mask.to_le_bytes());
                    h.update(&m.univ_arity.to_le_bytes());
                    h.update(&m.type_hash);
                }
                None => h.update(&[0]),
            }
            h.update(&e.state.max_revoked_epoch.to_le_bytes());
            for m in [&e.state.proved, &e.state.refuted] {
                h.update(&(m.len() as u32).to_le_bytes());
                for (ep, w) in m {
                    h.update(&ep.to_le_bytes());
                    wit(&mut h, w);
                }
            }
        }
        h.update(&(self.verified.len() as u64).to_le_bytes());
        for (c, v) in &self.verified {
            h.update(c);
            h.update(&v.caps.to_le_bytes());
            h.update(&v.axiom_mask.to_le_bytes());
            h.update(&[v.kind as u8]);
            h.update(&v.certified_rank.to_le_bytes());
        }
        h.finalize()
    }

    /// All active `CONFLICT_TRIPWIRE` pairs (same-`ClaimCID` and cross-`(caps, axiom_mask)`),
    /// sorted deterministically. A pure function of the state ⇒ converges with it.
    pub fn conflicts(&self) -> Vec<Conflict> {
        type Row = (Cid, ClaimMeta, Option<ProofWitness>, Option<ProofWitness>);
        let mut groups: BTreeMap<(Cid, u16), Vec<Row>> = BTreeMap::new();
        for (c, e) in &self.claims {
            let Some(m) = e.meta else { continue };
            let (_, p, r) = e.state.project_with(self.revoked);
            if p.is_some() || r.is_some() {
                groups
                    .entry((m.type_hash, m.univ_arity))
                    .or_default()
                    .push((*c, m, p, r));
            }
        }
        let mut out = Vec::new();
        for ((th, ua), rows) in groups {
            for (pc, pm, pw, _) in &rows {
                let Some(pw) = pw else { continue };
                for (rc, rm, _, rw) in &rows {
                    let Some(rw) = rw else { continue };
                    if comparable(pm, rm) {
                        out.push(Conflict {
                            kind: if pc == rc {
                                ConflictKind::SameClaim
                            } else {
                                ConflictKind::CrossCaps
                            },
                            proved_claim: *pc,
                            refuted_claim: *rc,
                            proved: *pw,
                            refuted: *rw,
                            type_hash: th,
                            univ_arity: ua,
                        });
                    }
                }
            }
        }
        out.sort_by(|a, b| {
            (a.proved_claim, a.refuted_claim).cmp(&(b.proved_claim, b.refuted_claim))
        });
        out
    }

    fn deps_closed(&self, s: &Slab) -> bool {
        s.deps.iter().all(|d| {
            self.verified.get(&d.cid).is_some_and(|v| {
                v.caps == d.caps
                    && v.axiom_mask == d.axiom_mask
                    && v.kind == d.kind
                    && v.certified_rank <= d.max_rank
            })
        })
    }
}

impl Replica {
    pub fn new() -> Replica {
        Replica::default()
    }

    pub fn quarantine_len(&self) -> usize {
        self.quarantine.len()
    }

    pub fn conflicts(&self) -> Vec<Conflict> {
        self.state.conflicts()
    }

    /// True while a tripwire is active: local promotion is halted.
    pub fn is_halted(&self) -> bool {
        !self.state.conflicts().is_empty()
    }

    fn apply_slab(&mut self, s: &Slab) {
        for m in &s.items {
            join_verified(&mut self.state.verified, m.cid, m.v);
        }
        for p in &s.promotions {
            match p {
                Promotion::Proved { meta, witness } => self.state.promote(meta, *witness, false),
                Promotion::Refuted {
                    meta,
                    witness,
                    shape,
                } => {
                    if refutation_lock_ok(shape, meta) {
                        self.state.promote(meta, *witness, true);
                    } else {
                        self.lock_rejections += 1;
                    }
                }
            }
        }
    }

    fn drain(&mut self) {
        loop {
            let Some(i) = self
                .quarantine
                .iter()
                .position(|q| self.state.deps_closed(q))
            else {
                return;
            };
            let s = self.quarantine.remove(i).expect("index valid");
            self.apply_slab(&s);
        }
    }

    /// Replication path: apply a remote/local op. Never halts (convergence must continue).
    pub fn apply(&mut self, op: &Op) -> Outcome {
        match op {
            Op::Revoke(e) => {
                self.state.revoke(*e);
                Outcome::Applied
            }
            Op::Admit(s) => {
                if self.state.deps_closed(s) {
                    self.apply_slab(s);
                    self.drain();
                    return Outcome::Applied;
                }
                if self.quarantine.iter().any(|q| q.slab_cid == s.slab_cid) {
                    return Outcome::Quarantined;
                }
                let mut evicted = false;
                if self.quarantine.len() >= MAX_QUARANTINE {
                    self.quarantine.pop_front();
                    evicted = true;
                }
                self.quarantine.push_back(s.clone());
                if evicted {
                    Outcome::QuarantinedEvicted
                } else {
                    Outcome::Quarantined
                }
            }
        }
    }

    /// Local Ring-2 admission: refused while a tripwire is active.
    pub fn admit_local(&mut self, s: &Slab) -> Result<Outcome, WireError> {
        if self.is_halted() {
            return Err(WireError::Halted);
        }
        Ok(self.apply(&Op::Admit(s.clone())))
    }

    /// Anti-entropy: join another replica's replicated state, then retry quarantined slabs.
    pub fn merge(&mut self, o: &Replica) {
        self.state.join(&o.state);
        self.drain();
    }
}

// ------------------------------------------------------------------------------------------
// Tripwire export
// ------------------------------------------------------------------------------------------

/// Exports both `.slab` blobs of every conflict (from the CAS) plus optional `R_N` transcripts to
/// `<evidence_root>/tripwire_<ts>/` and writes `MANIFEST.txt`. `transcript(proof_cid)` supplies the
/// Ring-2 `R_N` transcript bytes when known. Returns the export directory.
pub fn export_tripwire(
    cas_root: &Path,
    evidence_root: &Path,
    ts: u64,
    conflicts: &[Conflict],
    transcript: &dyn Fn(&Cid) -> Option<Vec<u8>>,
) -> Result<PathBuf, WireError> {
    let dir = evidence_root.join(format!("tripwire_{ts}"));
    let io = |op: &'static str, p: &Path, e: std::io::Error| WireError::Io {
        op,
        path: p.display().to_string(),
        code: e.raw_os_error().unwrap_or(0) as u32,
    };
    std::fs::create_dir_all(&dir).map_err(|e| io("create_dir_all", &dir, e))?;
    let mut man = String::new();
    for (i, c) in conflicts.iter().enumerate() {
        man.push_str(&format!(
            "conflict {i}: kind={:?} type_hash={} univ_arity={} proved_claim={} refuted_claim={}\n",
            c.kind,
            hex32(&c.type_hash),
            c.univ_arity,
            hex32(&c.proved_claim),
            hex32(&c.refuted_claim)
        ));
        for (role, w) in [("proved", &c.proved), ("refuted", &c.refuted)] {
            man.push_str(&format!(
                "  {role}: tcb_epoch={} rank={} cost={} proof_cid={} slab_cid={}\n",
                w.tcb_epoch,
                w.rank,
                w.cost,
                hex32(&w.proof_cid),
                hex32(&w.slab_cid)
            ));
            let sp = dir.join(format!("{i:04}_{role}_{}.slab", hex32(&w.slab_cid)));
            match cas::get(cas_root, &w.slab_cid) {
                Ok(b) => std::fs::write(&sp, b).map_err(|e| io("write", &sp, e))?,
                Err(e) => man.push_str(&format!("  {role}: slab unavailable: {e}\n")),
            }
            if let Some(t) = transcript(&w.proof_cid) {
                let tp = dir.join(format!("{i:04}_{role}_{}.rn", hex32(&w.proof_cid)));
                std::fs::write(&tp, t).map_err(|e| io("write", &tp, e))?;
            }
        }
    }
    let mp = dir.join("MANIFEST.txt");
    std::fs::write(&mp, man).map_err(|e| io("write", &mp, e))?;
    Ok(dir)
}

pub fn unix_now() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}
