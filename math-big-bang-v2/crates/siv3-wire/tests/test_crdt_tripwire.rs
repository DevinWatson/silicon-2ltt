//! Product-semilattice CRDT, quarantine and `CONFLICT_TRIPWIRE` tests, including the 10,000-step
//! 7-replica partition/drop/duplicate/reorder property test (hand-written deterministic PRNG).

use siv3_kernel::blake3;
use siv3_wire::cas;
use siv3_wire::crdt::*;
use siv3_wire::lru::{AST_CACHE_BYTES, AstCache, LruCache};
use siv3_wire::wal::{self, Wal};
use siv3_wire::{Cid, WireError};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 11) % n
    }
    fn chance(&mut self, pct: u64) -> bool {
        self.below(100) < pct
    }
}

fn h(tag: u8, a: u64, b: u64) -> Cid {
    let mut v = vec![tag];
    v.extend_from_slice(&a.to_le_bytes());
    v.extend_from_slice(&b.to_le_bytes());
    blake3::hash(&v)
}

fn tmp_dir(tag: &str) -> PathBuf {
    let p = Path::new(r"E:\math-big-bang-v2\tmp-tests").join(format!(
        "{tag}-{}-{}",
        std::process::id(),
        h(9, tag.len() as u64, 0)[0]
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    p
}

fn meta(ty: u64, ua: u16, caps: u64, ax: u64) -> ClaimMeta {
    ClaimMeta {
        caps,
        axiom_mask: ax,
        univ_arity: ua,
        type_hash: h(1, ty, 0),
    }
}

fn shape_for(m: &ClaimMeta) -> RefutationShape {
    RefutationShape {
        caps: m.caps,
        axiom_mask: m.axiom_mask,
        univ_arity: m.univ_arity,
        a_prime_hash: m.type_hash,
        is_pi_empty: true,
    }
}

fn witness(m: &ClaimMeta, epoch: u16, rank: u32, cost: u64, salt: u64, slab: Cid) -> ProofWitness {
    ProofWitness {
        tcb_epoch: epoch,
        rank,
        cost,
        proof_cid: proof_cid(&claim_cid(m), rank, &h(2, salt, cost)),
        slab_cid: slab,
    }
}

fn slab(id: u64, promotions: Vec<Promotion>) -> Slab {
    Slab {
        slab_cid: h(3, id, 0),
        deps: vec![],
        items: vec![],
        promotions,
    }
}

// ------------------------------------------------------------------------------------------
// Lattice laws
// ------------------------------------------------------------------------------------------

fn rand_claim_state(r: &mut Rng) -> ClaimState {
    let mut s = ClaimState::default();
    for _ in 0..r.below(6) {
        let m = meta(0, 0, 1, 0);
        let w = witness(
            &m,
            1 + r.below(5) as u16,
            r.below(4) as u32,
            r.below(5),
            r.below(6),
            h(3, r.below(3), 0),
        );
        match r.below(3) {
            0 => s.add_proved(w),
            1 => s.add_refuted(w),
            _ => s.revoke(r.below(5) as u16),
        }
    }
    s
}

#[test]
fn claim_state_join_is_commutative_associative_idempotent() {
    let mut r = Rng::new(1);
    for _ in 0..20_000 {
        let (a, b, c) = (
            rand_claim_state(&mut r),
            rand_claim_state(&mut r),
            rand_claim_state(&mut r),
        );
        let j = |x: &ClaimState, y: &ClaimState| {
            let mut z = x.clone();
            z.join(y);
            z
        };
        assert_eq!(j(&a, &b), j(&b, &a), "commutative");
        assert_eq!(j(&j(&a, &b), &c), j(&a, &j(&b, &c)), "associative");
        assert_eq!(j(&a, &a), a, "idempotent");
        // Projection never exposes a revoked witness, and is a monotone function of the join.
        let (m, p, rf) = j(&a, &b).project();
        for w in [p, rf].into_iter().flatten() {
            assert!(w.tcb_epoch > m);
        }
    }
}

#[test]
fn projection_matches_spec_min_by_rank_cost_proof_cid_over_unmasked_witnesses() {
    let m = meta(0, 0, 1, 0);
    let s0 = h(3, 0, 0);
    let w = |e, rank, cost, salt| witness(&m, e, rank, cost, salt, s0);
    let mut st = ClaimState::default();
    st.add_proved(w(1, 0, 1, 0)); // best overall, epoch 1
    st.add_proved(w(2, 0, 5, 1));
    st.add_proved(w(2, 1, 0, 2));
    assert_eq!(st.project().1.unwrap().cost, 1);
    st.revoke(1); // rollback of tcb_epoch 1: the cheap witness must not resurrect
    assert_eq!(st.project().1.unwrap().cost, 5);
    st.add_proved(w(1, 0, 0, 9)); // late, stale epoch-1 witness arrives after the rollback
    assert_eq!(st.project().1.unwrap().cost, 5);
    // The spec's lexicographic tie-breakers.
    let a = w(3, 2, 7, 1);
    let b = w(3, 2, 7, 2);
    let mut t = ClaimState::default();
    t.add_proved(a);
    t.add_proved(b);
    let want = if a.proof_cid < b.proof_cid { a } else { b };
    assert_eq!(t.project().1, Some(want));
}

// ------------------------------------------------------------------------------------------
// Refutation lock
// ------------------------------------------------------------------------------------------

#[test]
fn syntactic_refutation_lock() {
    let a = meta(1, 2, 3, 1);
    let good = shape_for(&a);
    assert_eq!(refutation_target(&good), Some(a));
    assert!(refutation_lock_ok(&good, &a));
    for bad in [
        RefutationShape {
            is_pi_empty: false,
            ..good
        },
        RefutationShape {
            a_prime_hash: h(1, 99, 0),
            ..good
        },
        RefutationShape { caps: 7, ..good },
        RefutationShape {
            axiom_mask: 0,
            ..good
        },
        RefutationShape {
            univ_arity: 3,
            ..good
        },
    ] {
        assert!(!refutation_lock_ok(&bad, &a), "{bad:?}");
    }
    assert_eq!(
        refutation_target(&RefutationShape {
            is_pi_empty: false,
            ..good
        }),
        None
    );
    // A rejected refutation never enters best_refuted and is counted.
    let mut rep = Replica::new();
    let w = witness(&a, 1, 0, 1, 1, h(3, 0, 0));
    let bad_shape = RefutationShape { caps: 7, ..good };
    rep.apply(&Op::Admit(slab(
        0,
        vec![Promotion::Refuted {
            meta: a,
            witness: w,
            shape: bad_shape,
        }],
    )));
    assert_eq!(rep.lock_rejections, 1);
    assert!(rep.state.claims.is_empty());
    rep.apply(&Op::Admit(slab(
        1,
        vec![Promotion::Refuted {
            meta: a,
            witness: w,
            shape: good,
        }],
    )));
    assert!(rep.state.project(&claim_cid(&a)).unwrap().2.is_some());
}

// ------------------------------------------------------------------------------------------
// Tripwire
// ------------------------------------------------------------------------------------------

fn proved(m: ClaimMeta, e: u16, salt: u64) -> Promotion {
    Promotion::Proved {
        meta: m,
        witness: witness(&m, e, 0, 1, salt, h(3, salt, 1)),
    }
}
fn refuted(m: ClaimMeta, e: u16, salt: u64) -> Promotion {
    Promotion::Refuted {
        meta: m,
        witness: witness(&m, e, 0, 1, salt, h(3, salt, 2)),
        shape: shape_for(&m),
    }
}

#[test]
fn same_caps_tripwire_halts_promotion_and_is_order_independent() {
    let a = meta(1, 0, 1, 0);
    let ops = [
        Op::Admit(slab(1, vec![proved(a, 2, 1)])),
        Op::Admit(slab(2, vec![refuted(a, 2, 2)])),
    ];
    let mut r1 = Replica::new();
    let mut r2 = Replica::new();
    for o in &ops {
        r1.apply(o);
    }
    for o in ops.iter().rev() {
        r2.apply(o);
    }
    for mut r in [r1.clone(), r2.clone()] {
        let c = r.conflicts();
        assert_eq!(c.len(), 1);
        assert_eq!(c[0].kind, ConflictKind::SameClaim);
        assert!(r.is_halted());
        assert!(matches!(
            r.admit_local(&slab(9, vec![])),
            Err(WireError::Halted)
        ));
    }
    assert_eq!(r1.conflicts(), r2.conflicts());
    assert_eq!(r1.state.digest(), r2.state.digest());
    // Replication still flows while halted; revoking the epoch clears the tripwire.
    r1.apply(&Op::Revoke(2));
    assert!(!r1.is_halted());
    assert!(r1.admit_local(&slab(9, vec![])).is_ok());
}

#[test]
fn cross_caps_tripwire_over_comparable_pairs_only() {
    let at = |caps, ax, ua| meta(5, ua, caps, ax);
    let check = |p: ClaimMeta, rf: ClaimMeta, expect: bool| {
        let ops = [
            Op::Admit(slab(1, vec![proved(p, 1, 1)])),
            Op::Admit(slab(2, vec![refuted(rf, 1, 2)])),
        ];
        let mut a = Replica::new();
        let mut b = Replica::new();
        for o in &ops {
            a.apply(o);
        }
        for o in ops.iter().rev() {
            b.apply(o);
        }
        assert_eq!(a.conflicts(), b.conflicts());
        assert_eq!(!a.conflicts().is_empty(), expect, "{p:?} vs {rf:?}");
        if expect {
            assert_eq!(a.conflicts()[0].kind, ConflictKind::CrossCaps);
            assert!(a.is_halted());
        }
    };
    check(at(1, 0, 0), at(3, 0, 0), true); // proved is weaker than refuted
    check(at(3, 0, 0), at(1, 0, 0), true); // and the converse direction
    check(at(1, 1, 0), at(3, 3, 0), true); // both masks comparable
    check(at(1, 0, 0), at(2, 0, 0), false); // incomparable caps
    check(at(1, 2, 0), at(3, 1, 0), false); // caps comparable but axiom masks are not
    check(at(1, 0, 0), at(3, 0, 1), false); // different univ_arity
    // Different type: never a conflict.
    let x = meta(5, 0, 1, 0);
    let y = meta(6, 0, 1, 0);
    let mut r = Replica::new();
    r.apply(&Op::Admit(slab(1, vec![proved(x, 1, 1), refuted(y, 1, 2)])));
    assert!(r.conflicts().is_empty());
}

#[test]
fn tripwire_export_writes_both_blobs_transcripts_and_manifest() {
    let dir = tmp_dir("tripwire-export");
    let cas_root = dir.join("cas");
    let s1 = vec![4u8; 4096];
    let s2 = vec![5u8; 8192];
    let mut b1 = s1.clone();
    b1[24..28].copy_from_slice(&4096u32.to_le_bytes());
    let mut b2 = s2.clone();
    b2[24..28].copy_from_slice(&8192u32.to_le_bytes());
    let c1 = cas::put(&cas_root, &b1).unwrap();
    let c2 = cas::put(&cas_root, &b2).unwrap();
    let a = meta(1, 0, 1, 0);
    let mut r = Replica::new();
    let pw = ProofWitness {
        slab_cid: c1,
        ..witness(&a, 1, 0, 1, 1, c1)
    };
    let rw = ProofWitness {
        slab_cid: c2,
        ..witness(&a, 1, 0, 1, 2, c2)
    };
    r.apply(&Op::Admit(slab(
        1,
        vec![Promotion::Proved {
            meta: a,
            witness: pw,
        }],
    )));
    r.apply(&Op::Admit(slab(
        2,
        vec![Promotion::Refuted {
            meta: a,
            witness: rw,
            shape: shape_for(&a),
        }],
    )));
    let c = r.conflicts();
    assert_eq!(c.len(), 1);
    let out = export_tripwire(&cas_root, &dir.join("evidence"), 1234, &c, &|p| {
        Some(p.to_vec())
    })
    .unwrap();
    assert!(out.ends_with(std::path::Path::new("evidence").join("tripwire_1234")));
    let mut slabs = 0;
    let mut rn = 0;
    for e in std::fs::read_dir(&out).unwrap().flatten() {
        let n = e.file_name().to_string_lossy().to_string();
        slabs += n.ends_with(".slab") as u32;
        rn += n.ends_with(".rn") as u32;
    }
    assert_eq!((slabs, rn), (2, 2));
    let man = std::fs::read_to_string(out.join("MANIFEST.txt")).unwrap();
    assert!(man.contains("kind=SameClaim"));
    assert_eq!(
        std::fs::read(out.join(format!("0000_proved_{}.slab", siv3_wire::hex32(&c1)))).unwrap(),
        b1
    );
    assert_eq!(
        std::fs::read(out.join(format!("0000_refuted_{}.slab", siv3_wire::hex32(&c2)))).unwrap(),
        b2
    );
    let _ = std::fs::remove_dir_all(&dir);
}

// ------------------------------------------------------------------------------------------
// Quarantine
// ------------------------------------------------------------------------------------------

fn chain(n: u64) -> Vec<Slab> {
    // S_k imports the THM item of S_{k-1}; ranks climb by one per THM edge (§8.1).
    let mut v: Vec<Slab> = vec![];
    for k in 0..n {
        let cid = h(4, k, 0);
        let deps = if k == 0 {
            vec![]
        } else {
            vec![Dep {
                cid: h(4, k - 1, 0),
                caps: 0,
                axiom_mask: 0,
                kind: Kind::Thm,
                max_rank: (k - 1) as u32,
            }]
        };
        let m = meta(k, 0, 0, 0);
        let items = vec![VerifiedItem {
            cid,
            v: Verified {
                caps: 0,
                axiom_mask: 0,
                kind: Kind::Thm,
                certified_rank: k as u32,
            },
        }];
        let w = witness(&m, 1, k as u32, 3, k, h(3, k, 0));
        v.push(Slab {
            slab_cid: h(3, k, 0),
            deps,
            items,
            promotions: vec![Promotion::Proved {
                meta: m,
                witness: w,
            }],
        });
    }
    v
}

#[test]
fn out_of_order_rank_quarantine_drains_to_the_in_order_state() {
    let slabs = chain(40);
    let mut fwd = Replica::new();
    for s in &slabs {
        assert_eq!(fwd.apply(&Op::Admit(s.clone())), Outcome::Applied);
    }
    let mut rev = Replica::new();
    for (i, s) in slabs.iter().enumerate().rev() {
        let o = rev.apply(&Op::Admit(s.clone()));
        if i > 0 {
            assert_eq!(o, Outcome::Quarantined, "slab {i} must wait for its import");
            assert!(
                rev.state.claims.is_empty(),
                "quarantine must never mutate CRDT state"
            );
        }
    }
    assert_eq!(
        rev.quarantine_len(),
        0,
        "root arrival drains the whole chain"
    );
    assert_eq!(rev.state, fwd.state);
    assert_eq!(rev.state.digest(), fwd.state.digest());
    // Shuffled orders (deterministic) converge too.
    let mut r = Rng::new(77);
    for _ in 0..50 {
        let mut idx: Vec<usize> = (0..slabs.len()).collect();
        for i in (1..idx.len()).rev() {
            idx.swap(i, r.below(i as u64 + 1) as usize);
        }
        let mut x = Replica::new();
        for i in idx {
            x.apply(&Op::Admit(slabs[i].clone()));
            x.apply(&Op::Admit(slabs[i].clone())); // duplicate delivery
        }
        assert_eq!(x.state, fwd.state);
        assert_eq!(x.quarantine_len(), 0);
    }
}

#[test]
fn dependency_must_match_exactly_and_respect_max_rank() {
    let mk = |dep: Dep| Slab {
        slab_cid: h(5, 0, 0),
        deps: vec![dep],
        items: vec![],
        promotions: vec![proved(meta(0, 0, 0, 0), 1, 0)],
    };
    let root = Slab {
        slab_cid: h(5, 1, 0),
        deps: vec![],
        items: vec![VerifiedItem {
            cid: h(6, 0, 0),
            v: Verified {
                caps: 1,
                axiom_mask: 2,
                kind: Kind::Thm,
                certified_rank: 3,
            },
        }],
        promotions: vec![],
    };
    let good = Dep {
        cid: h(6, 0, 0),
        caps: 1,
        axiom_mask: 2,
        kind: Kind::Thm,
        max_rank: 3,
    };
    let variants = [
        (good, true),
        (Dep { caps: 0, ..good }, false),
        (
            Dep {
                axiom_mask: 0,
                ..good
            },
            false,
        ),
        (
            Dep {
                kind: Kind::Def,
                ..good
            },
            false,
        ),
        (
            Dep {
                max_rank: 2,
                ..good
            },
            false,
        ),
        (
            Dep {
                max_rank: 9,
                ..good
            },
            true,
        ),
        (
            Dep {
                cid: h(6, 1, 0),
                ..good
            },
            false,
        ),
    ];
    for (d, ok) in variants {
        let mut r = Replica::new();
        r.apply(&Op::Admit(root.clone()));
        let o = r.apply(&Op::Admit(mk(d)));
        assert_eq!(o == Outcome::Applied, ok, "{d:?}");
        assert_eq!(r.quarantine_len(), usize::from(!ok));
    }
}

#[test]
fn quarantine_is_bounded_at_4096_with_fifo_eviction() {
    let mut r = Replica::new();
    let dep = Dep {
        cid: h(7, 0, 0),
        caps: 0,
        axiom_mask: 0,
        kind: Kind::Thm,
        max_rank: 0,
    };
    let before = r.state.clone();
    for i in 0..4096u64 {
        let s = Slab {
            slab_cid: h(8, i, 0),
            deps: vec![dep],
            items: vec![],
            promotions: vec![],
        };
        assert_eq!(r.apply(&Op::Admit(s)), Outcome::Quarantined);
    }
    assert_eq!(r.quarantine_len(), MAX_QUARANTINE);
    // Duplicate of a queued slab does not grow the queue.
    let dupe = Slab {
        slab_cid: h(8, 5, 0),
        deps: vec![dep],
        items: vec![],
        promotions: vec![],
    };
    assert_eq!(r.apply(&Op::Admit(dupe)), Outcome::Quarantined);
    assert_eq!(r.quarantine_len(), MAX_QUARANTINE);
    for i in 4096..4100u64 {
        let s = Slab {
            slab_cid: h(8, i, 0),
            deps: vec![dep],
            items: vec![],
            promotions: vec![],
        };
        assert_eq!(r.apply(&Op::Admit(s)), Outcome::QuarantinedEvicted);
        assert_eq!(r.quarantine_len(), MAX_QUARANTINE);
    }
    assert_eq!(r.state, before, "quarantine never mutates CRDT state");
    // The evicted (oldest) slabs are gone: satisfying the dep drains only the survivors.
    let root = Slab {
        slab_cid: h(8, 9999, 0),
        deps: vec![],
        items: vec![VerifiedItem {
            cid: dep.cid,
            v: Verified {
                caps: 0,
                axiom_mask: 0,
                kind: Kind::Thm,
                certified_rank: 0,
            },
        }],
        promotions: vec![],
    };
    assert_eq!(r.apply(&Op::Admit(root)), Outcome::Applied);
    assert_eq!(r.quarantine_len(), 0);
}

// ------------------------------------------------------------------------------------------
// Oracle + 10,000-step 7-replica property test
// ------------------------------------------------------------------------------------------

type Expect = BTreeMap<Cid, (ClaimMeta, Option<ProofWitness>, Option<ProofWitness>)>;

/// Independent specification of the converged state for a set of ops.
fn oracle(ops: &[&Op]) -> (u16, Expect, BTreeSet<Cid>) {
    let revoked = ops
        .iter()
        .filter_map(|o| {
            if let Op::Revoke(e) = o {
                Some(*e)
            } else {
                None
            }
        })
        .max()
        .unwrap_or(0);
    let slabs: Vec<&Slab> = ops
        .iter()
        .filter_map(|o| if let Op::Admit(s) = o { Some(s) } else { None })
        .collect();
    let mut verified: BTreeMap<Cid, Verified> = BTreeMap::new();
    let mut admitted = vec![false; slabs.len()];
    loop {
        let mut changed = false;
        for (i, s) in slabs.iter().enumerate() {
            if admitted[i] {
                continue;
            }
            let ok = s.deps.iter().all(|d| {
                verified.get(&d.cid).is_some_and(|v| {
                    v.caps == d.caps
                        && v.axiom_mask == d.axiom_mask
                        && v.kind == d.kind
                        && v.certified_rank <= d.max_rank
                })
            });
            if ok {
                admitted[i] = true;
                changed = true;
                for m in &s.items {
                    verified.entry(m.cid).or_insert(m.v);
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut ex: Expect = BTreeMap::new();
    let mut pend = BTreeSet::new();
    for (i, s) in slabs.iter().enumerate() {
        if !admitted[i] {
            pend.insert(s.slab_cid);
            continue;
        }
        for p in &s.promotions {
            let (m, w, is_ref) = match p {
                Promotion::Proved { meta, witness } => (meta, witness, false),
                Promotion::Refuted {
                    meta,
                    witness,
                    shape,
                } => {
                    if !(shape.is_pi_empty
                        && shape.a_prime_hash == meta.type_hash
                        && shape.caps == meta.caps
                        && shape.axiom_mask == meta.axiom_mask
                        && shape.univ_arity == meta.univ_arity)
                    {
                        continue;
                    }
                    (meta, witness, true)
                }
            };
            let e = ex.entry(claim_cid(m)).or_insert((*m, None, None));
            if w.tcb_epoch > revoked {
                let slot = if is_ref { &mut e.2 } else { &mut e.1 };
                if slot.is_none_or(|x| w.order(&x) == std::cmp::Ordering::Less) {
                    *slot = Some(*w);
                }
            }
        }
    }
    (revoked, ex, pend)
}

fn oracle_conflicts(ex: &Expect) -> Vec<(Cid, Cid, ConflictKind)> {
    let mut v = vec![];
    for (pc, (pm, pw, _)) in ex {
        if pw.is_none() {
            continue;
        }
        for (rc, (rm, _, rw)) in ex {
            if rw.is_none() || pm.type_hash != rm.type_hash || pm.univ_arity != rm.univ_arity {
                continue;
            }
            let cmp = (pm.caps & !rm.caps == 0 && pm.axiom_mask & !rm.axiom_mask == 0)
                || (rm.caps & !pm.caps == 0 && rm.axiom_mask & !pm.axiom_mask == 0);
            if cmp {
                v.push((
                    *pc,
                    *rc,
                    if pc == rc {
                        ConflictKind::SameClaim
                    } else {
                        ConflictKind::CrossCaps
                    },
                ));
            }
        }
    }
    v.sort_by_key(|x| (x.0, x.1));
    v
}

fn check_against_oracle(rep: &Replica, ops: &[&Op], what: &str) {
    let (rev, ex, pend) = oracle(ops);
    assert_eq!(rep.state.revoked, rev, "{what}: revoked floor");
    assert_eq!(rep.quarantine_len(), pend.len(), "{what}: quarantine size");
    for (c, (m, p, r)) in &ex {
        let got = rep
            .state
            .project(c)
            .unwrap_or_else(|| panic!("{what}: missing claim"));
        assert_eq!((got.1, got.2), (*p, *r), "{what}: projection of {m:?}");
    }
    for (c, e) in &rep.state.claims {
        if !ex.contains_key(c) {
            panic!("{what}: spurious claim {e:?}");
        }
    }
    let got: Vec<_> = rep
        .conflicts()
        .iter()
        .map(|c| (c.proved_claim, c.refuted_claim, c.kind))
        .collect();
    assert_eq!(got, oracle_conflicts(&ex), "{what}: tripwire set");
}

fn no_resurrection(rep: &Replica, what: &str) {
    for (c, e) in &rep.state.claims {
        let (m, p, r) = e.state.project_with(rep.state.revoked);
        for w in [p, r].into_iter().flatten() {
            assert!(
                w.tcb_epoch > m && w.tcb_epoch > rep.state.revoked,
                "{what}: resurrected epoch {} on {}",
                w.tcb_epoch,
                siv3_wire::hex32(c)
            );
        }
    }
}

struct Gen {
    r: Rng,
    next_slab: u64,
    pool: Vec<(Cid, Verified)>, // recently created items (deps draw from here)
}

impl Gen {
    fn op(&mut self) -> Op {
        if self.r.chance(6) {
            return Op::Revoke(self.r.below(4) as u16);
        }
        let id = self.next_slab;
        self.next_slab += 1;
        let mut deps = vec![];
        for _ in 0..self.r.below(3) {
            if self.pool.is_empty() {
                break;
            }
            let k = self.pool.len() - 1 - self.r.below(self.pool.len().min(12) as u64) as usize;
            let (cid, v) = self.pool[k];
            deps.push(Dep {
                cid,
                caps: v.caps,
                axiom_mask: v.axiom_mask,
                kind: v.kind,
                max_rank: v.certified_rank + self.r.below(2) as u32,
            });
        }
        let mut items = vec![];
        for j in 0..1 + self.r.below(2) {
            let kind = if self.r.chance(60) {
                Kind::Thm
            } else {
                Kind::Def
            };
            let rank = deps
                .iter()
                .map(|d| d.max_rank + u32::from(d.kind == Kind::Thm))
                .max()
                .unwrap_or(0);
            let v = Verified {
                caps: self.r.below(4),
                axiom_mask: self.r.below(3),
                kind,
                certified_rank: rank,
            };
            let cid = h(10, id, j);
            items.push(VerifiedItem { cid, v });
            self.pool.push((cid, v));
        }
        let mut promotions = vec![];
        for k in 0..self.r.below(3) {
            let m = meta(
                self.r.below(4),
                self.r.below(2) as u16,
                [1, 3, 2, 7][self.r.below(4) as usize],
                [0, 1, 3][self.r.below(3) as usize],
            );
            let w = witness(
                &m,
                1 + self.r.below(6) as u16,
                self.r.below(4) as u32,
                self.r.below(20),
                id * 7 + k,
                h(3, id, 0),
            );
            if self.r.chance(30) {
                let mut shape = shape_for(&m);
                if self.r.chance(15) {
                    shape.is_pi_empty = false;
                } else if self.r.chance(10) {
                    shape.caps ^= 4;
                }
                promotions.push(Promotion::Refuted {
                    meta: m,
                    witness: w,
                    shape,
                });
            } else {
                promotions.push(Promotion::Proved {
                    meta: m,
                    witness: w,
                });
            }
        }
        Op::Admit(Slab {
            slab_cid: h(3, id, 0),
            deps,
            items,
            promotions,
        })
    }
}

#[test]
fn ten_thousand_step_seven_replica_partition_drop_duplicate_reorder() {
    const N: usize = 7;
    let mut r = Rng::new(0xC0FFEE);
    let mut g = Gen {
        r: Rng::new(42),
        next_slab: 0,
        pool: vec![],
    };
    let mut reps: Vec<Replica> = (0..N).map(|_| Replica::new()).collect();
    let mut log: Vec<(Op, usize)> = vec![];
    let mut delivered: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); N];
    let mut part = [0usize; N];
    let (mut dropped, mut dups, mut blocked, mut merges) = (0u64, 0u64, 0u64, 0u64);
    for step in 0..10_000u64 {
        if step % 150 == 0 {
            // New partition layout (sometimes everyone connected).
            let groups = 1 + r.below(4) as usize;
            for p in part.iter_mut() {
                *p = r.below(groups as u64) as usize;
            }
        }
        let t = r.below(100);
        let touched;
        if t < 12 || log.is_empty() {
            let origin = r.below(N as u64) as usize;
            let op = g.op();
            reps[origin].apply(&op);
            log.push((op, origin));
            delivered[origin].insert(log.len() - 1);
            touched = origin;
        } else if t < 85 {
            // Delivery: random (re-ordered) op to a random replica; may be a duplicate.
            let k = r.below(log.len() as u64) as usize;
            let dst = r.below(N as u64) as usize;
            let origin = log[k].1;
            touched = dst;
            if part[origin] != part[dst] {
                blocked += 1;
            } else if r.chance(20) {
                dropped += 1;
            } else {
                if !delivered[dst].insert(k) {
                    dups += 1;
                }
                reps[dst].apply(&log[k].0);
                if r.chance(15) {
                    reps[dst].apply(&log[k].0); // immediate duplicate
                    dups += 1;
                }
            }
        } else {
            // State-based anti-entropy inside a partition.
            let (a, b) = (r.below(N as u64) as usize, r.below(N as u64) as usize);
            touched = a;
            if a != b && part[a] == part[b] {
                let other = reps[b].clone();
                reps[a].merge(&other);
                let un: BTreeSet<usize> = delivered[a].union(&delivered[b]).copied().collect();
                // Merge transfers ops' effects; treat as having seen the other's quarantine-free set
                // only for revocation/oracle bookkeeping: keep `delivered` conservative below.
                let _ = un;
                merges += 1;
            }
        }
        no_resurrection(&reps[touched], "step");
        if step % 1000 == 999 {
            // Replicas that never used state-merge are checked exactly against the oracle: see
            // the dedicated check at the end; here only global monotonicity is asserted.
            for rep in &reps {
                no_resurrection(rep, "periodic");
            }
        }
    }
    assert!(
        dropped > 100 && dups > 100 && blocked > 100 && merges > 50,
        "{dropped} {dups} {blocked} {merges}"
    );
    // Heal: every op reaches every replica in a different random order, with duplicates.
    let all: Vec<&Op> = log.iter().map(|(o, _)| o).collect();
    for rep in reps.iter_mut() {
        let mut idx: Vec<usize> = (0..log.len()).collect();
        for i in (1..idx.len()).rev() {
            idx.swap(i, r.below(i as u64 + 1) as usize);
        }
        for (n, i) in idx.into_iter().enumerate() {
            rep.apply(&log[i].0);
            if n % 5 == 0 {
                rep.apply(&log[i].0);
            }
        }
    }
    // Strong eventual consistency: identical replicated state everywhere, equal to the oracle.
    let d0 = reps[0].state.digest();
    for (i, rep) in reps.iter().enumerate() {
        assert_eq!(rep.state, reps[0].state, "replica {i} diverged");
        assert_eq!(rep.state.digest(), d0);
        assert_eq!(rep.conflicts(), reps[0].conflicts());
        no_resurrection(rep, "final");
        check_against_oracle(rep, &all, &format!("replica {i}"));
    }
    // Pairwise state merges in arbitrary order change nothing (idempotence / commutativity).
    let snapshot = reps[0].state.clone();
    for i in 0..N {
        for j in 0..N {
            let other = reps[j].clone();
            reps[i].merge(&other);
        }
    }
    assert_eq!(reps[3].state, snapshot);
    // The scenario really exercised both conflict kinds and the revocation mask.
    let kinds: BTreeSet<u8> = reps[0].conflicts().iter().map(|c| c.kind as u8).collect();
    assert_eq!(
        kinds.len(),
        2,
        "need both SameClaim and CrossCaps tripwires in the final state"
    );
    assert!(reps[0].state.revoked >= 1);
    assert!(reps[0].is_halted());
    let masked_somewhere = log.iter().any(|(o, _)| match o {
        Op::Admit(s) => s.promotions.iter().any(|p| match p {
            Promotion::Proved { witness, .. } | Promotion::Refuted { witness, .. } => {
                witness.tcb_epoch <= reps[0].state.revoked
            }
        }),
        _ => false,
    });
    assert!(masked_somewhere);
}

/// Replicas that only ever receive plain op deliveries (no state-merge) must match the oracle for
/// exactly the set of ops they have seen, at every checkpoint (order/duplicates irrelevant).
#[test]
fn every_replica_matches_the_oracle_for_the_ops_it_has_seen_at_all_times() {
    const N: usize = 7;
    let mut r = Rng::new(0xBEEF);
    let mut g = Gen {
        r: Rng::new(7),
        next_slab: 0,
        pool: vec![],
    };
    let mut reps: Vec<Replica> = (0..N).map(|_| Replica::new()).collect();
    let mut log: Vec<Op> = vec![];
    let mut seen: Vec<Vec<usize>> = vec![vec![]; N];
    let mut part = [0usize; N];
    let mut origin_of: Vec<usize> = vec![];
    for step in 0..10_000u64 {
        if step % 120 == 0 {
            for p in part.iter_mut() {
                *p = r.below(3) as usize;
            }
        }
        if r.chance(10) || log.is_empty() {
            let o = r.below(N as u64) as usize;
            let op = g.op();
            reps[o].apply(&op);
            seen[o].push(log.len());
            origin_of.push(o);
            log.push(op);
        } else {
            let k = r.below(log.len() as u64) as usize;
            let d = r.below(N as u64) as usize;
            if part[origin_of[k]] == part[d] && !r.chance(25) {
                reps[d].apply(&log[k]);
                seen[d].push(k);
                if r.chance(20) {
                    reps[d].apply(&log[k]);
                }
            }
        }
        if step % 1250 == 1249 {
            for i in 0..N {
                let set: BTreeSet<usize> = seen[i].iter().copied().collect();
                let ops: Vec<&Op> = set.iter().map(|k| &log[*k]).collect();
                check_against_oracle(&reps[i], &ops, &format!("step {step} replica {i}"));
            }
            // SEC: equal seen-sets imply equal states.
            for i in 0..N {
                for j in i + 1..N {
                    let (a, b): (BTreeSet<_>, BTreeSet<_>) =
                        (seen[i].iter().collect(), seen[j].iter().collect());
                    if a == b {
                        assert_eq!(reps[i].state, reps[j].state);
                    }
                }
            }
        }
    }
}

// ------------------------------------------------------------------------------------------
// WAL integration of CRDT_PROMOTE + LRU
// ------------------------------------------------------------------------------------------

#[test]
fn promote_record_roundtrip_and_wal_dangling_ref_detection() {
    let dir = tmp_dir("promote-wal");
    let mut b = vec![1u8; 4096];
    b[24..28].copy_from_slice(&4096u32.to_le_bytes());
    let (mut w, _) = Wal::open(&dir).unwrap();
    let (cid, _) = w.commit_slab(&b).unwrap();
    let m = meta(1, 0, 1, 0);
    let rec = PromoteRecord {
        claim: claim_cid(&m),
        refuted: true,
        witness: witness(&m, 3, 1, 9, 4, cid),
    };
    assert_eq!(PromoteRecord::decode(&rec.encode()), Some(rec));
    assert!(PromoteRecord::decode(&rec.encode()[1..]).is_none());
    w.append(wal::OP_CRDT_PROMOTE, &rec.encode()).unwrap();
    drop(w);
    assert!(siv3_wire::cas_check(&dir).unwrap().is_clean());
    // A promote that references a slab that is not in the CAS is a dangling ref.
    let (mut w, _) = Wal::open(&dir).unwrap();
    let ghost = PromoteRecord {
        witness: ProofWitness {
            slab_cid: h(11, 0, 0),
            ..rec.witness
        },
        ..rec
    };
    w.append(wal::OP_CRDT_PROMOTE, &ghost.encode()).unwrap();
    drop(w);
    let chk = siv3_wire::cas_check(&dir).unwrap();
    assert!(
        chk.issues
            .iter()
            .any(|i| matches!(i, siv3_wire::Issue::DanglingRef { cid, .. } if *cid == h(11, 0, 0)))
    );
    assert!(matches!(Wal::open(&dir), Err(WireError::Corrupt(_))));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn lru_cache_is_bounded_and_evicts_least_recently_used() {
    assert_eq!(AstCache::new().0.capacity(), 64 * 1024 * 1024);
    assert_eq!(AST_CACHE_BYTES, 64 << 20);
    let mut c: LruCache<u8> = LruCache::new(100);
    let k = |i: u64| h(12, i, 0);
    for i in 0..5 {
        assert!(c.insert(k(i), Arc::new(0), 30));
        assert!(c.used() <= 100);
    }
    assert_eq!(c.len(), 3); // 3 * 30 <= 100 < 4 * 30
    assert!(!c.contains(&k(0)) && !c.contains(&k(1)) && c.contains(&k(4)));
    assert!(c.get(&k(2)).is_some()); // touch 2: 3 is now the LRU
    c.insert(k(5), Arc::new(0), 30);
    assert!(c.contains(&k(2)) && !c.contains(&k(3)));
    assert!(
        !c.insert(k(6), Arc::new(0), 101),
        "oversized entries are never cached"
    );
    // Randomised bound check.
    let mut r = Rng::new(3);
    let mut c: LruCache<u8> = LruCache::new(10_000);
    for i in 0..20_000 {
        c.insert(k(r.below(500)), Arc::new(0), 1 + r.below(900));
        if i % 7 == 0 {
            c.get(&k(r.below(500)));
        }
        assert!(c.used() <= 10_000);
    }
    // 64 MiB AST cache evicts to stay under the bound.
    let mut a = AstCache::new();
    for i in 0..20u64 {
        a.put(h(13, i, 0), vec![0u8; 8 << 20]);
        assert!(a.0.used() <= AST_CACHE_BYTES);
    }
    assert_eq!(a.0.len(), 8);
    assert!(a.get(&h(13, 19, 0)).is_some() && a.get(&h(13, 0, 0)).is_none());
}
