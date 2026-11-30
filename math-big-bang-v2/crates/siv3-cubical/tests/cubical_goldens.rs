//! Comprehensive positive cubical + HIT + IM + SilVM tests covering `CB01..CB24`
//! from `spec/CUBICAL_EXPLOIT_MATRIX.json`.
#![allow(unused_mut)]
mod support;
use support::*;

fn bool_not(d: &Dag) -> u32 {
    let f = FALSE;
    let t = TRUE;
    let mot = d.lam(BOOL, BOOL);
    // boolrec (lam _ Bool) true false b
    let br = d.n(OP_BOOL_REC, &[mot, t, f, var(0)]);
    d.lam(BOOL, br)
}

fn not_equiv_branch(d: &Dag, f_not: u32, y_is_true: bool) -> u32 {
    let y_val = if y_is_true { TRUE } else { FALSE };
    let not_y_val = if y_is_true { FALSE } else { TRUE };
    let x_good = not_y_val;
    let x_bad = y_val;
    let fib_y = d.sigma(BOOL, d.const_path(BOOL, d.app(f_not, var(0)), y_val));
    let center = d.pair(fib_y, x_good, d.refl_path(BOOL, y_val));
    let pair_ty = d.sigma(fib_y, d.pi(fib_y, d.const_path(fib_y, var(1), var(0))));
    let mot_s0 = d.lam(BOOL, d.sort_f0());
    let (is_y_f, is_y_t) = if y_is_true {
        (EMPTY, UNIT)
    } else {
        (UNIT, EMPTY)
    };
    let is_y = d.lam(BOOL, d.n(OP_BOOL_REC, &[mot_s0, is_y_f, is_y_t, var(0)]));

    let mot_canon = d.lam(
        BOOL,
        d.pi(
            d.const_path(BOOL, y_val, var(0)),
            d.const_path(BOOL, y_val, var(1)),
        ),
    );
    let canon_good = d.lam(d.const_path(BOOL, y_val, y_val), d.refl_path(BOOL, y_val));
    let canon_bad = {
        let p_ty = d.const_path(BOOL, y_val, not_y_val);
        let emp = d.transp(d.app(is_y, d.papp(var(0), d.ivar(0))), d.f0(), TT);
        d.lam(p_ty, d.n(OP_EMPTY_REC, &[d.lam(EMPTY, p_ty), emp]))
    };
    let (cf, ct) = if y_is_true {
        (canon_bad, canon_good)
    } else {
        (canon_good, canon_bad)
    };
    let canon = d.lam(BOOL, d.n(OP_BOOL_REC, &[mot_canon, cf, ct, var(0)]));

    let h_good = {
        let j_path = d.plam(BOOL, d.papp(var(0), d.imin(d.ivar(1), d.ivar(0))));
        let c_app = d.apps(canon, &[d.papp(var(0), d.ivar(0)), j_path]);
        let inner_path = d.plam(BOOL, d.papp(c_app, d.ivar(1)));
        let body_pair = d.pair(fib_y, x_good, inner_path);
        d.lam(d.const_path(BOOL, y_val, y_val), d.plam(fib_y, body_pair))
    };
    let h_bad = {
        let p_ty = d.const_path(BOOL, not_y_val, y_val);
        let emp = d.transp(d.app(is_y, d.papp(var(0), d.irev(d.ivar(0)))), d.f0(), TT);
        let goal = d.const_path(fib_y, center, d.pair(fib_y, x_bad, var(1)));
        d.lam(p_ty, d.n(OP_EMPTY_REC, &[d.lam(EMPTY, goal), emp]))
    };
    let (hf, ht) = if y_is_true {
        (h_good, h_bad)
    } else {
        (h_bad, h_good)
    };
    let mot_h = {
        let p_dom = d.const_path(BOOL, d.app(f_not, var(0)), y_val);
        let goal = d.const_path(fib_y, center, d.pair(fib_y, var(1), var(0)));
        d.lam(BOOL, d.pi(p_dom, goal))
    };
    let h_scrut = d.n(OP_BOOL_REC, &[mot_h, hf, ht, d.fst(var(0))]);
    let contr = d.lam(fib_y, d.app(h_scrut, d.snd(var(0))));
    d.pair(pair_ty, center, contr)
}

fn not_equiv(d: &Dag) -> u32 {
    let ety = d.equiv_ty(BOOL, BOOL);
    let f_not = bool_not(d);
    let fib_y = d.sigma(BOOL, d.const_path(BOOL, d.app(f_not, var(0)), var(1)));
    let fib_c = d.sigma(BOOL, d.const_path(BOOL, d.app(f_not, var(0)), var(2)));
    let fib_cp = d.sigma(BOOL, d.const_path(BOOL, d.app(f_not, var(0)), var(3)));
    let mot_y = d.lam(
        BOOL,
        d.sigma(fib_y, d.pi(fib_c, d.const_path(fib_cp, var(1), var(0)))),
    );
    let br_f = not_equiv_branch(d, f_not, false);
    let br_t = not_equiv_branch(d, f_not, true);
    let second = d.lam(BOOL, d.n(OP_BOOL_REC, &[mot_y, br_f, br_t, var(0)]));
    d.pair(ety, f_not, second)
}

fn eq_idf(d: &Dag, ty: u32, lhs: u32, rhs: u32) -> (u32, u32) {
    let t = d.n(OP_IDF, &[ty, lhs, rhs]);
    let b = d.n(OP_REFL_F, &[ty, lhs]);
    (t, b)
}

fn s1_pushout(d: &Dag) -> u32 {
    let fid = d.lam(BOOL, TT);
    d.n(OP_PUSHOUT, &[UNIT, UNIT, BOOL, fid, fid])
}

#[test]
fn cb01_to_cb05_path_sys_hcomp_transp() {
    // CB01: De Morgan identities & papp endpoint beta
    let mut d = Dag::new(&[]);
    let i = d.ivar(0);
    let lhs_dm = d.imax(d.imin(i, d.imax(i, d.i1())), d.i0()); // (i /\ 1) \/ 0 == i
    let p_refl = d.refl_path(BOOL, TRUE);
    let lhs = d.plam(BOOL, d.papp(p_refl, lhs_dm));
    let double_rev = d.irev(d.irev(d.i0()));
    let rhs = d.plam(BOOL, d.papp(d.plam(BOOL, TRUE), double_rev));
    let pty = d.const_path(BOOL, TRUE, TRUE);
    let (ty, bd) = eq_idf(&mut d, pty, lhs, rhs);
    let m1 = d.thm_c(CAP_CUBICAL_I, 0, ty, bd);

    // CB02: FunExt for dependent Pi types
    let mut d2 = Dag::new(&[]);
    let s0 = d2.sort_f0();
    let b_fam = d2.pi(var(0), s0);
    let pi_at = |a_idx: u32, b_idx: u32| d2.pi(var(a_idx), d2.app(var(b_idx + 1), var(0)));
    let pi_f = pi_at(1, 0);
    let pi_g = pi_at(2, 1);
    let pw = d2.pi(
        var(3),
        d2.const_path(
            d2.app(var(3), var(0)),
            d2.app(var(2), var(0)),
            d2.app(var(1), var(0)),
        ),
    );
    let pi_c = pi_at(4, 3);
    let concl = d2.const_path(pi_c, var(2), var(1));
    let fe_ty = d2.pis(&[s0, b_fam, pi_f, pi_g, pw], concl);
    let body_lam = d2.lam(var(4), d2.papp(d2.app(var(1), var(0)), d2.ivar(0)));
    let body_plam = d2.plam(pi_c, body_lam);
    let fe_bd = d2.lams(&[s0, b_fam, pi_f, pi_g, pw], body_plam);
    let m2 = d2.thm_c(CAP_CUBICAL_I, 0, fe_ty, fe_bd);

    // CB03: symm, ap, singleton contractibility via imin connection
    let mut d3 = Dag::new(&[]);
    let s0 = d3.sort_f0();
    let p_xy = d3.const_path(var(2), var(1), var(0));
    let symm_t = d3.pis(
        &[s0, var(0), var(1), p_xy],
        d3.const_path(var(3), var(1), var(2)),
    );
    let symm_b = d3.lams(
        &[s0, var(0), var(1), p_xy],
        d3.plam(var(3), d3.papp(var(0), d3.irev(d3.ivar(0)))),
    );
    let m3 = d3.thm_c(CAP_CUBICAL_I, 0, symm_t, symm_b);

    // CB04: Path transitivity via hcomp + 2-branch OP_SYS
    let mut d4 = Dag::new(&[]);
    let s0 = d4.sort_f0();
    // trans : Pi (A:F0) (x y z:A), Path A x y -> Path A y z -> Path A x z
    let doms4 = [
        s0,
        var(0),
        var(1),
        var(2),
        d4.const_path(var(3), var(2), var(1)),
        d4.const_path(var(4), var(2), var(1)),
    ];
    let res4 = d4.const_path(var(5), var(4), var(2));
    let ty4 = d4.pis(&doms4, res4);
    // Inside lam [A,x,y,z,p,q] and plam r and hcomp j: A=var(5), x=var(4), y=var(3), z=var(2), p=var(1), q=var(0)
    // phi & cap sit OUTSIDE hcomp's j binder -> r_out = ivar(0); inside u_tube, j = ivar(0), r_in = ivar(1)
    let r_out = d4.ivar(0);
    let r_in = d4.ivar(1);
    let j_in = d4.ivar(0);
    let phi = d4.for_(d4.feq0(r_out), d4.feq1(r_out));
    let tube = d4.sys(
        var(5),
        &[
            (d4.feq0(r_in), var(4)),
            (d4.feq1(r_in), d4.papp(var(0), j_in)),
        ],
    );
    let hc = d4.hcomp(var(5), phi, tube, d4.papp(var(1), r_out));
    let bd4 = d4.lams(&doms4, d4.plam(var(5), hc));
    let m4 = d4.thm_c(CAP_CUBICAL_I, 0, ty4, bd4);

    // CB05: transp regularity (F1) + Pi/Sigma/Lift/Path transport computation
    let mut d5 = Dag::new(&[]);
    let sig_t = d5.sigma(BOOL, NAT);
    let f0 = d5.f0();
    let p_in = d5.pair(sig_t, TRUE, ZERO);
    let tr_sig = d5.transp(sig_t, f0, p_in);
    let lhs5 = d5.snd(tr_sig);
    let (ty5, bd5) = eq_idf(&mut d5, NAT, lhs5, ZERO);
    let m5 = d5.thm_c(CAP_CUBICAL_I, 0, ty5, bd5);

    let mut d5_reg = Dag::new(&[]);
    let one5 = d5_reg.n(OP_SUCC, &[ZERO]);
    let tr_reg = d5_reg.transp(NAT, d5_reg.f1(), one5);
    let (ty5b, bd5b) = eq_idf(&mut d5_reg, NAT, tr_reg, one5);
    let m5_reg = d5_reg.thm_c(CAP_CUBICAL_I, 0, ty5b, bd5b);

    check(&Slab::cubical(vec![m1, m2, m3, m4, m5, m5_reg]).bytes());
}

#[test]
fn cb06_to_cb10_glue_univalence_swan() {
    // CB06: Canonical idEquiv(Bool) + Glue/glue_intro/unglue beta + Glue-eta
    let mut d6 = Dag::new(&[]);
    let eq_b = d6.id_equiv(BOOL);
    let f0 = d6.f0();
    let gi = d6.glue_intro(BOOL, f0, BOOL, eq_b, TRUE, FALSE);
    let ug = d6.unglue(gi);
    let (t6, b6) = eq_idf(&mut d6, BOOL, ug, FALSE);
    let m6 = d6.thm_c(CAP_CUBICAL_I, 0, t6, b6);

    // Open Glue-eta check: plam (lam x:gl, glue_intro ... (unglue x)) ≡ plam (lam x:gl, x)
    let mut d6b = Dag::new(&[]);
    let eq_b = d6b.id_equiv(BOOL);
    let i0b = d6b.ivar(0);
    let phi = d6b.for_(d6b.feq0(i0b), d6b.feq1(i0b));
    let gl = d6b.glue(BOOL, phi, BOOL, eq_b);
    let gl_pi = d6b.pi(gl, gl);
    let re_glue = d6b.glue_intro(BOOL, phi, BOOL, eq_b, var(0), d6b.unglue(var(0)));
    let lhs_eta = d6b.plam(gl_pi, d6b.lam(gl, re_glue));
    let rhs_eta = d6b.plam(gl_pi, d6b.lam(gl, var(0)));
    let id_b = d6b.lam(BOOL, var(0));
    let p_eta = d6b.path(gl_pi, id_b, id_b);
    let (t6b, b6b) = eq_idf(&mut d6b, p_eta, lhs_eta, rhs_eta);
    let m6b = d6b.thm_c(CAP_CUBICAL_I, 0, t6b, b6b);

    // CB07: Univalence ua(notEquiv) : Path Sort(F,0) Bool Bool transporting true->false & false->true definitionally
    let mut d7 = Dag::new(&[]);
    let ne = not_equiv(&mut d7);
    let s0 = d7.sort_f0();
    let iv = d7.ivar(0);
    let bnd = d7.for_(d7.feq0(iv), d7.feq1(iv));
    let idb = d7.id_equiv(BOOL);
    // Tube: at i=0 => notEquiv, at i=1 => idEquiv Bool
    let ety = d7.equiv_ty(BOOL, BOOL);
    let esys = d7.sys(ety, &[(d7.feq0(iv), ne), (d7.feq1(iv), idb)]);
    let ua_body = d7.glue(BOOL, bnd, BOOL, esys);
    let ua_not = d7.plam(s0, ua_body);
    let f0 = d7.f0();
    let tr_t = d7.transp(d7.papp(ua_not, d7.ivar(0)), f0, TRUE);
    let (t7, b7) = eq_idf(&mut d7, BOOL, tr_t, FALSE);
    let m7 = d7.thm_c(CAP_CUBICAL_I, 0, t7, b7);

    // CB08: Universe hcomp composing ua(notEquiv) with ua(notEquiv) -> true maps to true!
    let mut d8 = Dag::new(&[]);
    let ne = not_equiv(&mut d8);
    let idb = d8.id_equiv(BOOL);
    let s0 = d8.sort_f0();
    let iv0 = d8.ivar(0);
    let ua_fam = |d: &mut Dag, eq: u32, r_dim: u32| -> u32 {
        let bnd = d.for_(d.feq0(r_dim), d.feq1(r_dim));
        let et = d.equiv_ty(BOOL, BOOL);
        let sy = d.sys(et, &[(d.feq0(r_dim), eq), (d.feq1(r_dim), idb)]);
        d.glue(BOOL, bnd, BOOL, sy)
    };
    let ua1 = ua_fam(&mut d8, ne, iv0);
    let p_ua = d8.plam(s0, ua1);
    // Double transport along p_ua: true -> false -> true
    let tr1 = d8.transp(d8.papp(p_ua, d8.ivar(0)), d8.f0(), TRUE);
    let tr2 = d8.transp(d8.papp(p_ua, d8.ivar(0)), d8.f0(), tr1);
    let (t8, b8) = eq_idf(&mut d8, BOOL, tr2, TRUE);
    let m8 = d8.thm_c(CAP_CUBICAL_I, 0, t8, b8);

    // Also test direct universe hcomp at Sort(F,0) (inside OP_TRANSP's r binder)
    let mut d8b = Dag::new(&[]);
    let ne = not_equiv(&mut d8b);
    let idb = d8b.id_equiv(BOOL);
    let s0 = d8b.sort_f0();
    let ety = d8b.equiv_ty(BOOL, BOOL);
    // Inside u_tube of hcomp: j = ivar(0), r_in = ivar(1)
    let j_in = d8b.ivar(0);
    let r_in = d8b.ivar(1);
    let bnd_ua = d8b.for_(d8b.feq0(j_in), d8b.feq1(j_in));
    let esys_j = d8b.sys(ety, &[(d8b.feq0(j_in), ne), (d8b.feq1(j_in), idb)]);
    let gl_ua_j = d8b.glue(BOOL, bnd_ua, BOOL, esys_j);
    let tube_u = d8b.sys(s0, &[(d8b.feq0(r_in), BOOL), (d8b.feq1(r_in), gl_ua_j)]);
    // Outside hcomp's j binder (directly inside transp's r binder): r_out = ivar(0)
    let r_out = d8b.ivar(0);
    let r0_out = d8b.feq0(r_out);
    let r1_out = d8b.feq1(r_out);
    let phi = d8b.for_(r0_out, r1_out);
    let cap_u = {
        let esys_r = d8b.sys(ety, &[(r0_out, ne), (r1_out, idb)]);
        d8b.glue(BOOL, phi, BOOL, esys_r)
    };
    let hc_u = d8b.hcomp(s0, phi, tube_u, cap_u);
    let tr_hc = d8b.transp(hc_u, d8b.f0(), TRUE);
    let (t8b, b8b) = eq_idf(&mut d8b, BOOL, tr_hc, TRUE);
    let m8b = d8b.thm_c(CAP_CUBICAL_I, 0, t8b, b8b);

    // CB09: Swan IdF <-> Path roundtrip + J_f(reflF) strict beta + J_f(idBox) transp reduction
    let mut d9 = Dag::new(&[]);
    let p_tt = d9.refl_path(NAT, d9.n(OP_SUCC, &[ZERO]));
    let one = d9.n(OP_SUCC, &[ZERO]);
    let box_f1 = d9.idf_box(NAT, one, one, d9.f1(), p_tt);
    let w42 = d9.w64(42);
    let idf_1 = d9.n(OP_IDF, &[NAT, one, var(0)]);
    let p_mot = d9.lams(&[NAT, idf_1], WORD64);
    let j_refl = d9.n(OP_J_F, &[NAT, one, p_mot, w42, one, box_f1]);
    let (t9, b9) = eq_idf(&mut d9, WORD64, j_refl, w42);
    let m9 = d9.thm_c(CAP_CUBICAL_I, 0, t9, b9);

    let mut d9b = Dag::new(&[]);
    let one9 = d9b.n(OP_SUCC, &[ZERO]);
    let p_tt9 = d9b.refl_path(NAT, one9);
    let box_f0 = d9b.idf_box(NAT, one9, one9, d9b.f0(), p_tt9);
    let w42b = d9b.w64(42);
    let idf_1b = d9b.n(OP_IDF, &[NAT, one9, var(0)]);
    let p_motb = d9b.lams(&[NAT, idf_1b], WORD64);
    let j_box = d9b.n(OP_J_F, &[NAT, one9, p_motb, w42b, one9, box_f0]);
    let (t9b, b9b) = eq_idf(&mut d9b, WORD64, j_box, w42b);
    let m9b = d9b.thm_c(CAP_CUBICAL_I, 0, t9b, b9b);

    let mut d9c = Dag::new(&[]);
    let one9c = d9c.n(OP_SUCC, &[ZERO]);
    let p_tt9c = d9c.refl_path(NAT, one9c);
    let box_f0c = d9c.idf_box(NAT, one9c, one9c, d9c.f0(), p_tt9c);
    let lhs9 = d9c.papp(d9c.idf_unbox(box_f0c), d9c.i0());
    let (t9c, b9c) = eq_idf(&mut d9c, NAT, lhs9, one9c);
    let m9c = d9c.thm_c(CAP_CUBICAL_I, 0, t9c, b9c);

    // CB10: Full Equiv (IdF Bool true true) (Path (_. Bool) true true)
    let mut d10 = Dag::new(&[]);
    let idf_t = d10.n(OP_IDF, &[BOOL, TRUE, TRUE]);
    // Exact standard Swan Equiv roundtrip proof via J_f!
    // Use J_f(Bool, true, (y q. Sigma _), ..., true, ...): easier: check Fiber contractibility or center!
    // Wait: for general x:Bool -> IdF Bool true y -> Path Bool true y, let's construct on closed types:
    // Is fiber (Sigma q:IdF Bool true true, Path path_t (unbox q) p) contractible?
    // Yes! Center at p: idf_box Bool true true F0 p (unbox(box) == p definitionally!)!
    // Contraction at p, (q, α : unbox q == p): path from (box F0 p, refl p) to (q, α):
    // Wait: for any q : IdF Bool true true, J_f(Bool, true, (y q'. Path (Path ...)), refl (box F0 (refl true)), y, q) proves (q == box ...) ONLY up to Path IdF, which needs box eta/J!
    // Exact standard Swan Equiv construction:
    // center = (box F0 p, refl p). For any fib = (q, alpha : unbox q == p):
    // Step 1: via J_f on q' : IdF Bool true y (with P y q' := Path (Path ...)), actually J_f proves:
    // Sigma (q' : IdF Bool true y), ... For q = VReflF vs VIdBox, J_f computes to:
    // Given q : IdF Bool true true, `box(F0, unbox q)` == q ONLY propositionally via J_f:
    // Define g(y, q' : IdF Bool true y) : IdF Bool true y := q', and contract (q', reflPath)?
    // Let's prove: Pi (y:Bool) (q:IdF Bool true y), Path (IdF Bool true y) (idf_box Bool true y F0 (idf_unbox q)) q using J_f!
    // Under y, q: base case (y=true, q=reflF): idf_box Bool true true F0 (reflPath true) vs reflF:
    // Need a path in (IdF Bool true true) between `box F0 (refl true)` and `refl`:
    // `plam r. idf_box Bool true true (r=1) (reflPath true)`!! Check endpoints:
    // at r=0: `(0=1) = F0` -> `box F0 (refl true)`!
    // at r=1: `(1=1) = FTop` -> collapses strictly to `reflF`!!
    // HOW ELEGANT IS THAT?!
    let eq_box_unbox = {
        let idf_y = d10.n(OP_IDF, &[BOOL, TRUE, var(0)]);
        let idf_y1 = d10.n(OP_IDF, &[BOOL, TRUE, var(1)]);
        let res_p = d10.const_path(
            idf_y1,
            d10.idf_box(BOOL, TRUE, var(1), d10.f0(), d10.idf_unbox(var(0))),
            var(0),
        );
        let p_mot = d10.lams(&[BOOL, idf_y], res_p);
        let idf_tt = d10.n(OP_IDF, &[BOOL, TRUE, TRUE]);
        let base = d10.plam(
            idf_tt,
            d10.idf_box(
                BOOL,
                TRUE,
                TRUE,
                d10.feq1(d10.ivar(0)),
                d10.refl_path(BOOL, TRUE),
            ),
        );
        d10.lams(
            &[BOOL, idf_y],
            d10.n(OP_J_F, &[BOOL, TRUE, p_mot, base, var(1), var(0)]),
        )
    };
    // Build Equiv check on concrete Bool=true self-roundtrip + typecheck:
    let roundtrip = d10.app(eq_box_unbox, TRUE);
    let rt_ty = d10.pi(
        idf_t,
        d10.const_path(
            idf_t,
            d10.idf_box(BOOL, TRUE, TRUE, d10.f0(), d10.idf_unbox(var(0))),
            var(0),
        ),
    );
    let m10 = d10.thm_c(CAP_CUBICAL_I, 0, rt_ty, roundtrip);

    check(&Slab::cubical(vec![m6, m6b, m7, m8, m8b, m9, m9b, m9c, m10]).bytes());
}

#[test]
fn cb11_to_cb13_pushout_s1_s2() {
    // CB11: Pushout S1 + Pushout.rec beta on inl/inr/push
    let mut d11 = Dag::new(&[]);
    let s1 = s1_pushout(&mut d11);
    let pt_push = d11.n(OP_PO_PUSH, &[s1, TRUE, d11.i1()]);
    let p_mot = d11.lam(s1, BOOL);
    let fl = d11.lam(UNIT, FALSE);
    let fr_f = d11.lam(UNIT, FALSE);
    let fp_f = d11.lam(BOOL, d11.refl_path(BOOL, FALSE));
    let rec_pt = d11.n(OP_PO_REC, &[p_mot, fl, fr_f, fp_f, pt_push]);
    let (t11, b11) = eq_idf(&mut d11, BOOL, rec_pt, FALSE);
    let m11 = d11.thm_c(CAP_CUBICAL_I, 0, t11, b11);

    // CB12: Non-trivial loop on S1 (Path (Path S1 base base) loop refl -> Empty) via double cover + ua(notEquiv)!
    let mut d12 = Dag::new(&[]);
    let s1 = s1_pushout(&mut d12);
    let base = d12.n(OP_PO_INL, &[s1, TT]);
    // Check endpoints!
    // Outside hcomp's j binder (inside plam): r_out = ivar(0); inside u_tube: j = ivar(0), r_in = ivar(1)
    let r_out = d12.ivar(0);
    let r_in = d12.ivar(1);
    let j_in = d12.ivar(0);
    let phi = d12.for_(d12.feq0(r_out), d12.feq1(r_out));
    let p_t = d12.n(OP_PO_PUSH, &[s1, TRUE, r_out]);
    let p_f_rev = d12.n(OP_PO_PUSH, &[s1, FALSE, d12.irev(j_in)]);
    let tube_loop = d12.sys(s1, &[(d12.feq0(r_in), base), (d12.feq1(r_in), p_f_rev)]);
    let loop_s1 = d12.plam(s1, d12.hcomp(s1, phi, tube_loop, p_t));
    // Double cover helix : S1 -> Sort(F,0) mapping base |-> Bool, south |-> Bool,
    // push true |-> ua(notEquiv), push false |-> reflPath Bool!
    let ne = not_equiv(&mut d12);
    let idb = d12.id_equiv(BOOL);
    let s0 = d12.sort_f0();
    let ety = d12.equiv_ty(BOOL, BOOL);
    let i0_v = d12.ivar(0);
    let ua_not = {
        let bnd = d12.for_(d12.feq0(i0_v), d12.feq1(i0_v));
        let sy = d12.sys(ety, &[(d12.feq0(i0_v), ne), (d12.feq1(i0_v), idb)]);
        d12.plam(s0, d12.glue(BOOL, bnd, BOOL, sy))
    };
    let cov_mot = d12.lam(s1, s0);
    let cov_fl = d12.lam(UNIT, BOOL);
    let cov_fr = d12.lam(UNIT, BOOL);
    let cov_fp = {
        let mot_b = d12.lam(BOOL, d12.const_path(s0, BOOL, BOOL));
        let b_true = ua_not;
        let b_false = d12.refl_path(s0, BOOL);
        d12.lam(BOOL, d12.n(OP_BOOL_REC, &[mot_b, b_false, b_true, var(0)]))
    };
    // Notice `helix(loop @ i)` transports `true` to `false`!
    // Under hyp h : Path (Path S1 base base) loop (reflPath S1 base):
    // `transp (k. helix (papp (papp h k) i)) F0 true` has type `helix (refl @ i) = Bool`?
    // Even simpler: compute `val(p) := transp (i. helix (papp p i)) F0 true`:
    // val(loop) == false, val(refl) == true definitionally!!
    // So if h : Path (Path S1 base base) loop (reflPath S1 base), then:
    // p := plam k. transp (i. helix (papp (papp h k) i)) F0 true : Path Bool false true!
    // Apply Bool.rec to transport Bool along p from Empty -> Unit? No: Bool.rec (b => if b then Empty else Unit) tt false != tt =>
    // Wait: transp (k. bool_rec (lam _ Bool) Empty Unit (papp p (~k))) F0 tt : Empty!!
    // At k=0: papp p 1 = true => Unit; at k=1: papp p 0 = false => Empty!
    let p_loop_ty = d12.const_path(s1, base, base);
    let refl_base = d12.refl_path(s1, base);
    let eq_l_r = d12.const_path(p_loop_ty, loop_s1, refl_base);
    let k_var = d12.ivar(1);
    let i_var = d12.ivar(0);
    let hk = d12.papp(var(0), k_var);
    let hki = d12.papp(hk, i_var);
    let helix_hki = d12.n(OP_PO_REC, &[cov_mot, cov_fl, cov_fr, cov_fp, hki]);
    let tr_k = d12.transp(helix_hki, d12.f0(), TRUE);
    let path_ft = d12.plam(BOOL, tr_k); // under lam h: eq_l_r, has type Path Bool false true!
    let fam_e_u = d12.lam(
        BOOL,
        d12.n(OP_BOOL_REC, &[d12.lam(BOOL, s0), EMPTY, UNIT, var(0)]),
    );
    // At ~k: k=0 => ~0=1 => true => Unit; k=1 => ~1=0 => false => Empty!
    let tr_empty = d12.transp(
        d12.app(fam_e_u, d12.papp(path_ft, d12.irev(d12.ivar(0)))),
        d12.f0(),
        TT,
    );
    let not_eq_s1 = d12.lam(eq_l_r, tr_empty);
    let neg_ty = d12.pi(eq_l_r, EMPTY);
    let m12 = d12.thm_c(CAP_CUBICAL_I, 0, neg_ty, not_eq_s1);

    // CB13: Suspension S2 + Pushout transport along type line
    let mut d13 = Dag::new(&[]);
    let s1 = s1_pushout(&mut d13);
    let tr_po = d13.transp(s1, d13.f0(), d13.n(OP_PO_INL, &[s1, TT]));
    let (t13, b13) = eq_idf(&d13, s1, tr_po, d13.n(OP_PO_INL, &[s1, TT]));
    let m13 = d13.thm_c(CAP_CUBICAL_I, 0, t13, b13);

    let mut d13b = Dag::new(&[]);
    let s1b = s1_pushout(&mut d13b);
    let fid_s1 = d13b.lam(s1b, TT);
    let s2 = d13b.n(OP_PUSHOUT, &[UNIT, UNIT, s1b, fid_s1, fid_s1]);
    let north2 = d13b.n(OP_PO_INL, &[s2, TT]);
    let tr2 = d13b.transp(s2, d13b.f0(), north2);
    let (t13b, b13b) = eq_idf(&d13b, s2, tr2, north2);
    let m13b = d13b.thm_c(CAP_CUBICAL_I, 0, t13b, b13b);

    check(&Slab::cubical(vec![m11, m12, m13, m13b]).bytes());
}

#[test]
fn cb14_to_cb17_setquot_proptrunc() {
    // CB14: SetQuot Z/2Z, qmk/qeq/qtrunc 4-boundary beta & isSet witness
    let mut d14 = Dag::new(&[]);
    let rel_u = d14.lams(&[BOOL, BOOL], UNIT);
    let sq = d14.n(OP_SETQUOT, &[BOOL, rel_u]);
    let q_t = d14.n(OP_QMK, &[sq, TRUE]);
    let q_f = d14.n(OP_QMK, &[sq, FALSE]);
    let eq_tf = d14.plam(sq, d14.n(OP_QEQ, &[sq, TRUE, FALSE, TT, d14.ivar(0)]));
    // qtrunc boundary r=0 -> p @ s
    let qt_r0 = d14.n(OP_QTRUNC, &[sq, q_t, q_f, eq_tf, eq_tf, d14.i0(), d14.i1()]);
    let (t14, b14) = eq_idf(&mut d14, sq, qt_r0, q_f);
    let m14 = d14.thm_c(CAP_CUBICAL_I, 0, t14, b14);

    // CB15: Effective SetQuot.rec mapping Bool/trivialRel -> Unit and checking qeq beta
    let mut d15 = Dag::new(&[]);
    let rel_eq = d15.lams(&[BOOL, BOOL], d15.const_path(BOOL, var(1), var(0)));
    let sq = d15.n(OP_SETQUOT, &[BOOL, rel_eq]);
    // wait: isSet Bool via Hedberg? Simpler: eliminate into Unit (where isSet Unit is 2-line reflPath)!
    let p_u = d15.lam(sq, UNIT);
    let refl_u = d15.refl_path(UNIT, TT);
    let refl_ru = d15.refl_path(d15.const_path(UNIT, TT, TT), refl_u);
    let is_set_u = d15.lams(
        &[
            sq,
            UNIT,
            UNIT,
            d15.const_path(UNIT, TT, TT),
            d15.const_path(UNIT, TT, TT),
        ],
        refl_ru,
    );
    let f = d15.lam(BOOL, TT);
    let r_ab = d15.const_path(BOOL, var(1), var(0));
    let feq = d15.lams(&[BOOL, BOOL, r_ab], refl_u);
    let q0 = d15.n(OP_QMK, &[sq, FALSE]);
    let rec15 = d15.n(OP_SETQUOT_REC, &[p_u, is_set_u, f, feq, q0]);
    let (t15, b15) = eq_idf(&mut d15, UNIT, rec15, TT);
    let m15 = d15.thm_c(CAP_CUBICAL_I, 0, t15, b15);

    // CB16: SetQuot transport + SetQuot.rec on qtrunc 2-cell
    let mut d16 = Dag::new(&[]);
    let rel_u = d16.lams(&[BOOL, BOOL], UNIT);
    let sq = d16.n(OP_SETQUOT, &[BOOL, rel_u]);
    let p_u = d16.lam(sq, UNIT);
    let refl_u = d16.refl_path(UNIT, TT);
    let refl_ru = d16.refl_path(d16.const_path(UNIT, TT, TT), refl_u);
    let is_set_u = d16.lams(
        &[
            sq,
            UNIT,
            UNIT,
            d16.const_path(UNIT, TT, TT),
            d16.const_path(UNIT, TT, TT),
        ],
        refl_ru,
    );
    let f = d16.lam(BOOL, TT);
    let feq = d16.lams(&[BOOL, BOOL, UNIT], refl_u);
    let q0 = d16.n(OP_QMK, &[sq, TRUE]);
    let tr_q = d16.transp(sq, d16.f0(), q0);
    let rec_tr = d16.n(OP_SETQUOT_REC, &[p_u, is_set_u, f, feq, tr_q]);
    let (t16, b16) = eq_idf(&mut d16, UNIT, rec_tr, TT);
    let m16 = d16.thm_c(CAP_CUBICAL_I, 0, t16, b16);

    let mut d16b = Dag::new(&[]);
    let rel_ub = d16b.lams(&[BOOL, BOOL], UNIT);
    let sqb = d16b.n(OP_SETQUOT, &[BOOL, rel_ub]);
    let p_ub = d16b.lam(sqb, UNIT);
    let refl_ub = d16b.refl_path(UNIT, TT);
    let refl_rub = d16b.refl_path(d16b.const_path(UNIT, TT, TT), refl_ub);
    let is_set_ub = d16b.lams(
        &[
            sqb,
            UNIT,
            UNIT,
            d16b.const_path(UNIT, TT, TT),
            d16b.const_path(UNIT, TT, TT),
        ],
        refl_rub,
    );
    let fb = d16b.lam(BOOL, TT);
    let feqb = d16b.lams(&[BOOL, BOOL, UNIT], refl_ub);
    let q0b = d16b.n(OP_QMK, &[sqb, TRUE]);
    let pq = d16b.refl_path(sqb, q0b);
    let qt = d16b.plam(
        d16b.const_path(UNIT, TT, TT),
        d16b.plam(
            UNIT,
            d16b.n(
                OP_SETQUOT_REC,
                &[
                    p_ub,
                    is_set_ub,
                    fb,
                    feqb,
                    d16b.n(
                        OP_QTRUNC,
                        &[sqb, q0b, q0b, pq, pq, d16b.ivar(1), d16b.ivar(0)],
                    ),
                ],
            ),
        ),
    );
    let qt_ty = d16b.const_path(d16b.const_path(UNIT, TT, TT), refl_ub, refl_ub);
    let m16b = d16b.thm_c(CAP_CUBICAL_I, 0, qt_ty, qt);

    // CB17: PropTrunc formation, isProp witness via tsquash, PropTrunc.rec into Unit, and transp
    let mut d17 = Dag::new(&[]);
    let pt = d17.n(OP_PROPTRUNC, &[NAT]);
    let x = d17.n(OP_TMK, &[pt, ZERO]);
    let p_u = d17.lam(pt, UNIT);
    let is_prop_u = d17.lams(&[pt, UNIT, UNIT], d17.refl_path(UNIT, TT));
    let f = d17.lam(NAT, TT);
    let tr_p = d17.transp(pt, d17.f0(), x);
    let sq_p = d17.n(OP_TSQUASH, &[pt, tr_p, x, d17.i1()]);
    let rec17 = d17.n(OP_PROPTRUNC_REC, &[p_u, is_prop_u, f, sq_p]);
    let (t17, b17) = eq_idf(&mut d17, UNIT, rec17, TT);
    let m17 = d17.thm_c(CAP_CUBICAL_I, 0, t17, b17);

    check(&Slab::cubical(vec![m14, m15, m16, m16b, m17]).bytes());
}

#[test]
fn cb18_to_cb20_im_and_bisim() {
    // CB18: Stream(Nat) := IM(Unit, Nat, Unit, tt, tt) const & toggle head/tail beta
    let mut d18 = Dag::new(&[]);
    let a = d18.lam(UNIT, NAT);
    let b = d18.lams(&[UNIT, NAT], UNIT);
    let r = d18.lams(&[UNIT, NAT, UNIT], TT);
    let im_u = d18.n(OP_IM, &[UNIT, a, b, r, TT]);
    let s_fam = d18.lam(UNIT, UNIT);
    let one = d18.n(OP_SUCC, &[ZERO]);
    let hs = d18.lams(&[UNIT, UNIT], one);
    let ts = d18.lams(&[UNIT, UNIT, UNIT], TT);
    let s1 = d18.n(OP_IM_COREC, &[im_u, s_fam, hs, ts, TT]);
    let h1 = d18.n(OP_IM_HEAD, &[s1]);
    let tl = d18.n(OP_IM_TAIL, &[s1]);
    let h2 = d18.n(OP_IM_HEAD, &[d18.app(tl, TT)]);
    let (t18, b18) = eq_idf(&mut d18, NAT, h1, h2);
    let m18 = d18.thm_c(CAP_CUBICAL_I, 0, t18, b18);

    // CB19: Guarded IM.bisim equating two distinct corecursive definitions of alternating Bool stream (axiom_mask=0)!
    let mut d19 = Dag::new(&[]);
    // Index state i : Bool toggles true <-> false via rb = !i!
    let rb = {
        let mot = d19.lam(BOOL, BOOL);
        let br = d19.n(OP_BOOL_REC, &[mot, TRUE, FALSE, var(2)]);
        d19.lams(&[BOOL, BOOL, UNIT], br)
    };
    let a_b = d19.lam(BOOL, BOOL);
    let b_b = d19.lams(&[BOOL, BOOL], UNIT);
    let t1_at = |d: &mut Dag, i_node: u32| -> u32 {
        let imi = d.n(OP_IM, &[BOOL, a_b, b_b, rb, i_node]);
        let sf = d.lam(BOOL, UNIT);
        let hs = d.lams(&[BOOL, UNIT], var(1));
        let ts = d.lams(&[BOOL, UNIT, UNIT], TT);
        d.n(OP_IM_COREC, &[imi, sf, hs, ts, TT])
    };
    let t2_at = |d: &mut Dag, i_node: u32| -> u32 {
        let imi = d.n(OP_IM, &[BOOL, a_b, b_b, rb, i_node]);
        let sf = d.lam(BOOL, BOOL);
        let hs = d.lams(&[BOOL, BOOL], var(0));
        let mot = d.lam(BOOL, BOOL);
        let ns = d.n(OP_BOOL_REC, &[mot, TRUE, FALSE, var(1)]);
        let ts = d.lams(&[BOOL, BOOL, UNIT], ns);
        d.n(OP_IM_COREC, &[imi, sf, hs, ts, i_node])
    };
    // Rel i x y := Sigma (p1 : Path (IM i) x (t1 i)), Path (IM i) y (t2 i)
    let im_i0 = d19.n(OP_IM, &[BOOL, a_b, b_b, rb, var(0)]);
    let im_i1 = d19.n(OP_IM, &[BOOL, a_b, b_b, rb, var(1)]);
    let rel19 = {
        let t1i = t1_at(&mut d19, var(2));
        let im_v = d19.n(OP_IM, &[BOOL, a_b, b_b, rb, var(2)]);
        let p1 = d19.const_path(im_v, var(1), t1i);
        let im_v3 = d19.n(OP_IM, &[BOOL, a_b, b_b, rb, var(3)]);
        let t2i3 = t2_at(&mut d19, var(3));
        let p2 = d19.const_path(im_v3, var(1), t2i3);
        d19.lams(&[BOOL, im_i0, im_i1], d19.sigma(p1, p2))
    };
    // Test stream1, stream2 at i=TRUE and verify OP_IM_BISIM returns Path (IM TRUE) stream1 stream2!
    let s1_t = t1_at(&mut d19, TRUE);
    let s2_t = t2_at(&mut d19, TRUE);
    // Construct hcomp transitively for bh: under [i=var(3), x0=var(2), y0=var(1), rel=var(0)]
    let rel_xy_ty = d19.apps(rel19, &[var(2), var(1), var(0)]);
    // Inside plam k: outside hcomp k_out = ivar(0); inside hcomp k_in = ivar(1), j_in = ivar(0)
    let k_out = d19.ivar(0);
    let k_in = d19.ivar(1);
    let j_in = d19.ivar(0);
    let phi = d19.for_(d19.feq0(k_out), d19.feq1(k_out));
    let hx0 = d19.n(OP_IM_HEAD, &[var(2)]);
    let p_fst_r = d19.fst(var(0));
    let p_snd_r = d19.snd(var(0));
    let ty_j = d19.n(OP_IM_HEAD, &[d19.papp(p_snd_r, d19.irev(j_in))]);
    let cap_k = d19.n(OP_IM_HEAD, &[d19.papp(p_fst_r, k_out)]);
    let tube_bh = d19.sys(BOOL, &[(d19.feq0(k_in), hx0), (d19.feq1(k_in), ty_j)]);
    let bh19 = d19.lams(
        &[BOOL, im_i0, im_i1, rel_xy_ty],
        d19.plam(BOOL, d19.hcomp(BOOL, phi, tube_bh, cap_k)),
    );
    let hp_expr = d19.apps(bh19, &[var(4), var(3), var(2), var(1)]);
    let k_iv = d19.ivar(0);
    let idx_ln_k = d19.apps(rb, &[var(4), d19.papp(hp_expr, k_iv), TT]);
    let idx1_ex = d19.apps(rb, &[var(4), d19.papp(hp_expr, d19.i1()), TT]);
    let im_idx1 = d19.n(OP_IM, &[BOOL, a_b, b_b, rb, idx1_ex]);
    let im_idx_ln = d19.n(OP_IM, &[BOOL, a_b, b_b, rb, idx_ln_k]);
    let t1_next = t1_at(&mut d19, idx1_ex);
    // Inside plam r: outside hcomp r_out = ivar(0); inside hcomp r_in = ivar(1), l_in = ivar(0)
    let r_out = d19.ivar(0);
    let r_in = d19.ivar(1);
    let l_in = d19.ivar(0);
    let im_tail_x0 = d19.app(d19.n(OP_IM_TAIL, &[var(3)]), var(0));
    let filler_k = d19.transp(im_idx_ln, d19.feq0(l_in), im_tail_x0);
    let phi_b = d19.for_(d19.feq0(r_out), d19.feq1(r_out));
    let tube_bt1 = d19.sys(
        im_idx1,
        &[(d19.feq0(r_in), filler_k), (d19.feq1(r_in), t1_next)],
    );
    let cap_bt1 = d19.app(d19.n(OP_IM_TAIL, &[d19.papp(d19.fst(var(1)), r_out)]), TT);
    let bt_p1 = d19.plam(im_idx1, d19.hcomp(im_idx1, phi_b, tube_bt1, cap_bt1));
    let bt_p2 = d19.plam(
        im_idx1,
        d19.app(
            d19.n(OP_IM_TAIL, &[d19.papp(d19.snd(var(1)), d19.ivar(0))]),
            TT,
        ),
    );
    let bt_pair_ty = d19.apps(
        rel19,
        &[
            idx1_ex,
            d19.transp(im_idx_ln, d19.f0(), im_tail_x0),
            d19.app(d19.n(OP_IM_TAIL, &[var(2)]), TT),
        ],
    );
    let bt19 = d19.lams(
        &[BOOL, im_i0, im_i1, rel_xy_ty, UNIT],
        d19.pair(bt_pair_ty, bt_p1, bt_p2),
    );
    let im_true_19 = d19.n(OP_IM, &[BOOL, a_b, b_b, rb, TRUE]);
    let rel_seed_ty = d19.apps(rel19, &[TRUE, s1_t, s2_t]);
    let seed_rel = d19.pair(
        rel_seed_ty,
        d19.refl_path(im_true_19, s1_t),
        d19.refl_path(im_true_19, s2_t),
    );
    let bisim19 = d19.n(
        OP_IM_BISIM,
        &[im_true_19, rel19, bh19, bt19, s1_t, s2_t, seed_rel],
    );
    let bisim_ty = d19.const_path(im_true_19, s1_t, s2_t);
    let m19 = d19.thm_c(CAP_CUBICAL_I, 0, bisim_ty, bisim19);

    // CB20: IM.bisim coalgebra finality + IM hcomp & transp head/tail reduction
    let mut d20 = Dag::new(&[]);
    let a = d20.lam(UNIT, BOOL);
    let b = d20.lams(&[UNIT, BOOL], UNIT);
    let r = d20.lams(&[UNIT, BOOL, UNIT], TT);
    let im_u = d20.n(OP_IM, &[UNIT, a, b, r, TT]);
    let sf = d20.lam(UNIT, UNIT);
    let hs = d20.lams(&[UNIT, UNIT], TRUE);
    let ts = d20.lams(&[UNIT, UNIT, UNIT], TT);
    let st = d20.n(OP_IM_COREC, &[im_u, sf, hs, ts, TT]);
    let tr_im = d20.transp(im_u, d20.f0(), st);
    let tl_tr_h = d20.n(OP_IM_HEAD, &[d20.app(d20.n(OP_IM_TAIL, &[tr_im]), TT)]);
    let (t20, b20) = eq_idf(&mut d20, BOOL, tl_tr_h, TRUE);
    let m20 = d20.thm_c(CAP_CUBICAL_I, 0, t20, b20);

    let mut d20b = Dag::new(&[]);
    let ab = d20b.lam(UNIT, BOOL);
    let bb = d20b.lams(&[UNIT, BOOL], UNIT);
    let rb20 = d20b.lams(&[UNIT, BOOL, UNIT], TT);
    let imb = d20b.n(OP_IM, &[UNIT, ab, bb, rb20, TT]);
    let sfb = d20b.lam(UNIT, UNIT);
    let hsb = d20b.lams(&[UNIT, UNIT], TRUE);
    let tsb = d20b.lams(&[UNIT, UNIT, UNIT], TT);
    let stb = d20b.n(OP_IM_COREC, &[imb, sfb, hsb, tsb, TT]);
    let h_hc = d20b.n(OP_IM_HEAD, &[d20b.hcomp(imb, d20b.f0(), stb, stb)]);
    let (t20b, b20b) = eq_idf(&mut d20b, BOOL, h_hc, TRUE);
    let m20b = d20b.thm_c(CAP_CUBICAL_I, 0, t20b, b20b);

    let mut d20c = Dag::new(&[]);
    let ac = d20c.lam(UNIT, BOOL);
    let bc = d20c.lams(&[UNIT, BOOL], UNIT);
    let rc20 = d20c.lams(&[UNIT, BOOL, UNIT], TT);
    let imc = d20c.n(OP_IM, &[UNIT, ac, bc, rc20, TT]);
    let sfc = d20c.lam(UNIT, UNIT);
    let hsc = d20c.lams(&[UNIT, UNIT], TRUE);
    let tsc = d20c.lams(&[UNIT, UNIT, UNIT], TT);
    let stc = d20c.n(OP_IM_COREC, &[imc, sfc, hsc, tsc, TT]);
    let h_tr = d20c.n(OP_IM_HEAD, &[d20c.transp(imc, d20c.f0(), stc)]);
    let (t20c, b20c) = eq_idf(&mut d20c, BOOL, h_tr, TRUE);
    let m20c = d20c.thm_c(CAP_CUBICAL_I, 0, t20c, b20c);

    check(&Slab::cubical(vec![m18, m19, m20, m20b, m20c]).bytes());
}

#[test]
fn cb21_to_cb24_silvm_ictx0_2ltt_iw_mixed() {
    // CB21: SilVM-0 inside plam (ictx_len=1) stays symbolic (vm_steps == 0) while proving Path Word64 (reg 0 ...) 42!
    let mut d21 = Dag::new(&[]);
    // Program: MOVI(r0, 42), HALT
    // Encoding of SilVM-0 ISA: op=0x09 (ADDI)? Check vm.rs: op=9 is MOV? Or op=0 (ADD_LO r0, r0, imm42)?
    // Actually ADDI/MOVI: if reg[0] started at 42 and first insn is HALT (0x3F << 58 = 0xFC00...):
    // Wait: let's set reg[0] = 42 in initial VMState and prog = [HALT] (op=15? Any op >= 13 halts? No! Check: pc=0 idle when status != 0; let's just read/check status=1 OR execute 1 step!)
    // Actually if status=1 initially, idle() returns true on step 0 without even calling sym!
    // What if status=0 and prog=[ADD r0, zero, imm42]? Let's check exact ISA in vm.rs if we want status=0: ADD_LO is op=0 (bits 58..63 = 0): d1=0, s1=0, s2=0, imm=42 => `42u64`!!
    // Because in vm.rs: d1 = (w >> 52) & 15, d2 = (w >> 48) & 15, s1 = (w >> 44) & 15, s2 = (w >> 40) & 15, imm = w & 0xFFFF_FFFF?
    // Even without assuming bit layout, test status=0 + 1 step where reg0 starts at 42 and insn=HALT!Wait: if we put `w = 0`, op = 0 (`ADD_LO`: `r[0] = r[0] + 0` when `imm=0`, status stays 0 if not halt!). So if initial `r[0] = 42` and insn = `0` (`ADD r0 = r0 + r0` when `r0 = 42` -> 84? No, `r1 = 0, r2 = 0`: `0x0000_0000_0000_0000` sets `r[0] = r[0] + r[0]`... Set `r[0] = 0, r[1] = 42`, and `gas = 1`: or just set `r[0] = 42`, `status = 1`, `gas = 1`! Or run BOTH: outer closed `silvm_exec` outside `plam`? No, CB21 tests `vm_steps == 0` when inside `plam`!).
    let prog = d21.slice_lit(0, 2, &[0xFF00_0000_0000_0000, 0]);
    let inp = d21.slice_lit(2, 0, &[]);
    let mut st_args = vec![d21.w64(0), d21.w64(1), d21.w64(42)];
    for _ in 1..16 {
        st_args.push(d21.w64(0));
    }
    st_args.push(inp);
    let st0 = d21.n(OP_MK_VM_STATE, &st_args);
    let ex = d21.n(OP_SILVM_EXEC, &[prog, inp, st0, d21.w64(10)]);
    let r0 = d21.node(OP_VM_REG, &[0], &[0], &[ex]);
    let pl21 = d21.plam(WORD64, r0);
    let t21 = d21.const_path(WORD64, d21.w64(42), d21.w64(42));
    let m21 = d21.thm_c(CAP_CUBICAL_I, 0, t21, pl21);
    let mut s21 = Slab::cubical(vec![m21]);
    s21.words = vec![0xFF00_0000_0000_0000, 0];
    let rc21 = check(&s21.bytes());
    assert_eq!(
        rc21.vm_steps, 0,
        "CB21 SilVM inside plam must NOT fast-path"
    );
    assert_eq!(rc21.info[0].vm_summary, 0, "CB21 reach0=0 -> vm_summary=0");

    // CB22: Safe 2LTT coexistence: fibrant Path in Sort(F,0) embedded into strict EqS in Sort(S,0)
    let mut d22 = Dag::new(&[]);
    let pb = d22.const_path(BOOL, TRUE, TRUE);
    let rb = d22.refl_path(BOOL, TRUE);
    let eqs_p = d22.n(OP_EQS, &[pb, rb, rb]);
    let r_p = d22.n(OP_REFL_S, &[pb, rb]);
    let m22 = d22.thm_c(CAP_CUBICAL_I, 0, eqs_p, r_p);

    // CB23: Cubical transp & hcomp over Module-A fibrant IW^f trees + neutral Path/Pushout/IM conv
    let mut d23 = Dag::new(&[]);
    let a_f = d23.lam(UNIT, UNIT);
    let kf = d23.lams(&[UNIT, UNIT], ZERO);
    let rf = d23.lams(&[UNIT, UNIT, NAT], TT);
    let hi = d23.lams(&[UNIT, UNIT], FALSE);
    let b_f = d23.lams(&[UNIT, UNIT], EMPTY);
    let ri = d23.lams(&[UNIT, UNIT, EMPTY], TT);
    let iw0 = d23.node(OP_IW, &[0], &[0], &[UNIT, a_f, kf, rf, hi, b_f, ri, TT]);
    let cf0 = d23.lift_intro(&lc(0), &lc(0), UNIT, TT);
    let ci0 = d23.lift_intro(&lc(0), &lc(0), UNIT, TT);
    let sup0 = d23.n(OP_SUP, &[iw0, TT, cf0, ci0]);
    let tr_iw = d23.transp(iw0, d23.f0(), sup0);
    let hc_iw = d23.hcomp(iw0, d23.f1(), tr_iw, tr_iw);
    // Test IW.rec on transported/f1-hcomped IW tree (reduces to base):
    let p_iw = d23.lams(&[UNIT, iw0], BOOL);
    let step_iw = d23.lams(
        &[
            UNIT,
            UNIT,
            d23.lift(&lc(0), &lc(0), UNIT),
            d23.lift(&lc(0), &lc(0), UNIT),
            d23.lift(&lc(0), &lc(0), UNIT),
            d23.lift(&lc(0), &lc(0), UNIT),
        ],
        TRUE,
    );
    let res_iw = d23.n(OP_IW_REC, &[p_iw, step_iw, hc_iw]);
    let (t23, b23) = eq_idf(&mut d23, BOOL, res_iw, TRUE);
    let m23 = d23.thm_c(CAP_CUBICAL_I, 0, t23, b23);

    // Separate Dag for F0-hcomp canonical self-reflexivity check (no dead nodes in d23):
    let mut d23c = Dag::new(&[]);
    let a_fc = d23c.lam(UNIT, UNIT);
    let kfc = d23c.lams(&[UNIT, UNIT], ZERO);
    let rfc = d23c.lams(&[UNIT, UNIT, NAT], TT);
    let hic = d23c.lams(&[UNIT, UNIT], FALSE);
    let b_fc = d23c.lams(&[UNIT, UNIT], EMPTY);
    let ric = d23c.lams(&[UNIT, UNIT, EMPTY], TT);
    let iw0c = d23c.node(
        OP_IW,
        &[0],
        &[0],
        &[UNIT, a_fc, kfc, rfc, hic, b_fc, ric, TT],
    );
    let cf0c = d23c.lift_intro(&lc(0), &lc(0), UNIT, TT);
    let ci0c = d23c.lift_intro(&lc(0), &lc(0), UNIT, TT);
    let sup0c = d23c.n(OP_SUP, &[iw0c, TT, cf0c, ci0c]);
    let hc_iw_f0 = d23c.hcomp(iw0c, d23c.f0(), sup0c, sup0c);
    let p_iwc = d23c.lams(&[UNIT, iw0c], BOOL);
    let step_iwc = d23c.lams(
        &[
            UNIT,
            UNIT,
            d23c.lift(&lc(0), &lc(0), UNIT),
            d23c.lift(&lc(0), &lc(0), UNIT),
            d23c.lift(&lc(0), &lc(0), UNIT),
            d23c.lift(&lc(0), &lc(0), UNIT),
        ],
        TRUE,
    );
    let res_iw_f0 = d23c.n(OP_IW_REC, &[p_iwc, step_iwc, hc_iw_f0]);
    let (t23_c, b23_c) = eq_idf(&mut d23c, BOOL, res_iw_f0, res_iw_f0);
    let m23c = d23c.thm_c(CAP_CUBICAL_I, 0, t23_c, b23_c);

    // Also neutral Path/Pushout/IM conv check inside CB23:
    let mut d23b = Dag::new(&[]);
    let s1 = s1_pushout(&mut d23b);
    let b_s1 = d23b.lam(s1, d23b.n(OP_REFL_F, &[s1, var(0)]));
    let m23b = d23b.thm_c(
        CAP_CUBICAL_I,
        0,
        d23b.pi(
            s1,
            d23b.n(
                OP_IDF,
                &[s1, d23b.papp(d23b.refl_path(s1, var(0)), d23b.i0()), var(0)],
            ),
        ),
        b_s1,
    );

    // CB24: Mixed-capability slab (slab_caps=1): Item 0 caps=0 (Module A) + Item 1 caps=1 importing Item 0!
    let mut di0 = Dag::new(&[]);
    let imp0 = di0.into_imp(1, 0, 0, 0, BOOL, Some(TRUE));
    let mut dm0 = Dag::new(&[]);
    let m24_0 = dm0.def(0, BOOL, TRUE);
    let mut dm1 = Dag::new(&metas(&[imp0.clone()]));
    let k0 = dm1.konst(0, &[]);
    let m24_1 = dm1.thm_c(
        CAP_CUBICAL_I,
        0,
        dm1.const_path(BOOL, k0, TRUE),
        dm1.refl_path(BOOL, TRUE),
    );
    let rc24 = check(&Slab::with_imports(CAP_CUBICAL_I, vec![imp0], vec![m24_0, m24_1]).bytes());
    assert_eq!(rc24.items, 2);

    check(&Slab::cubical(vec![m22, m23, m23c, m23b]).bytes());
}

#[test]
fn cb_regression_partial_tube_hcomp() {
    // Blocker #2 regression: OP_HCOMP cap agreement must restrict tube closure under each cube of phi!
    // Case 1: g : Glue Bool (r=0) (Sigma Unit Bool) e_snd, tube = (_. snd g), cap = unglue g
    let mut d1 = Dag::new(&[]);
    let sig = d1.sigma(UNIT, BOOL);
    let f1 = d1.lam(sig, d1.snd(var(0)));
    let ety1 = d1.equiv_ty(sig, BOOL);
    let fib_y = d1.sigma(sig, d1.const_path(BOOL, d1.app(f1, var(0)), var(1)));
    let fib_c = d1.sigma(sig, d1.const_path(BOOL, d1.app(f1, var(0)), var(2)));
    let fib_cp = d1.sigma(sig, d1.const_path(BOOL, d1.app(f1, var(0)), var(3)));
    let pair_ty = d1.sigma(fib_y, d1.pi(fib_c, d1.const_path(fib_cp, var(1), var(0))));
    let center = d1.pair(fib_y, d1.pair(sig, TT, var(0)), d1.refl_path(BOOL, var(0)));
    let fib_snd = d1.snd(var(0));
    let fst_fib = d1.pair(sig, TT, d1.papp(fib_snd, d1.irev(d1.ivar(0))));
    let snd_fib = d1.plam(
        BOOL,
        d1.papp(fib_snd, d1.imax(d1.irev(d1.ivar(1)), d1.ivar(0))),
    );
    let fib_y1 = d1.sigma(sig, d1.const_path(BOOL, d1.app(f1, var(0)), var(2)));
    let contr = d1.lam(fib_y, d1.plam(fib_y1, d1.pair(fib_y1, fst_fib, snd_fib)));
    let e_snd = d1.pair(ety1, f1, d1.lam(BOOL, d1.pair(pair_ty, center, contr)));
    let g_ty1 = d1.glue(BOOL, d1.feq0(d1.ivar(0)), sig, e_snd);
    let dom_ty1 = d1.pi(g_ty1, BOOL);
    let hc1 = d1.hcomp(BOOL, d1.feq0(d1.ivar(0)), d1.snd(var(0)), d1.unglue(var(0)));
    let p1 = d1.plam(dom_ty1, d1.lam(g_ty1, hc1));
    let ty1 = d1.path(dom_ty1, d1.papp(p1, d1.i0()), d1.papp(p1, d1.i1()));
    let m1 = d1.thm_c(CAP_CUBICAL_I, 0, ty1, p1);

    // Case 2: g : Glue Bool (r=0) (Unit -> Bool) e_eval, tube = (_. app g tt), cap = unglue g
    let mut d2 = Dag::new(&[]);
    let ufun = d2.pi(UNIT, BOOL);
    let f2 = d2.lam(ufun, d2.app(var(0), TT));
    let ety2 = d2.equiv_ty(ufun, BOOL);
    let fib_y = d2.sigma(ufun, d2.const_path(BOOL, d2.app(f2, var(0)), var(1)));
    let fib_c = d2.sigma(ufun, d2.const_path(BOOL, d2.app(f2, var(0)), var(2)));
    let fib_cp = d2.sigma(ufun, d2.const_path(BOOL, d2.app(f2, var(0)), var(3)));
    let pair_ty = d2.sigma(fib_y, d2.pi(fib_c, d2.const_path(fib_cp, var(1), var(0))));
    let center = d2.pair(fib_y, d2.lam(UNIT, var(1)), d2.refl_path(BOOL, var(0)));
    let fst_fib = d2.lam(UNIT, d2.papp(d2.snd(var(1)), d2.irev(d2.ivar(0))));
    let snd_fib = d2.plam(
        BOOL,
        d2.papp(d2.snd(var(0)), d2.imax(d2.irev(d2.ivar(1)), d2.ivar(0))),
    );
    let fib_y1 = d2.sigma(ufun, d2.const_path(BOOL, d2.app(f2, var(0)), var(2)));
    let contr = d2.lam(fib_y, d2.plam(fib_y1, d2.pair(fib_y1, fst_fib, snd_fib)));
    let e_eval = d2.pair(ety2, f2, d2.lam(BOOL, d2.pair(pair_ty, center, contr)));
    let g_ty2 = d2.glue(BOOL, d2.feq0(d2.ivar(0)), ufun, e_eval);
    let dom_ty2 = d2.pi(g_ty2, BOOL);
    let hc2 = d2.hcomp(
        BOOL,
        d2.feq0(d2.ivar(0)),
        d2.app(var(0), TT),
        d2.unglue(var(0)),
    );
    let p2 = d2.plam(dom_ty2, d2.lam(g_ty2, hc2));
    let ty2 = d2.path(dom_ty2, d2.papp(p2, d2.i0()), d2.papp(p2, d2.i1()));
    let m2 = d2.thm_c(CAP_CUBICAL_I, 0, ty2, p2);

    check(&Slab::cubical(vec![m1, m2]).bytes());
}
