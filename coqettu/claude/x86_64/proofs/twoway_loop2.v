(* twoway_strstr -- the second maximal-suffix loop, the choice of the critical position and the
   memcmp call (cases of twoway_proof.v).  Written by Claude Opus 5.5 (claude-opus-5-5) and
   checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.twoway_strstr_amd64 CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_callback CoqEtTu.lib.twoway_words.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.memcmp_proof CoqEtTu.proofs.memchr_proof
               CoqEtTu.proofs.twoway_inv.
Open Scope N.


Lemma tw_loop2: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  PRE_AT s0 m h n Lh Ln 0x1246e7 s2 ->
  nextinv twoway_code (tw_invs s0 m h n Lh Ln) tw_exit false ((Addr 0x1246e7, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold PRE_AT, tw_invs in PRE.
  destruct PRE as (I & jp & k & p & I1 & p1 & MS & RDI & RCX & RDX & R10 & MX1 & PER1 & P1 & MIN1 & QI & QP & R15 & RSI & R12 & (SF & SL & RSP & OK) & TB & LNH).
  pose proof OK as (NH & ZH & NN & ZN & LN0 & LB & LnB & OVh & OVn).
  pose proof MS as (MB1 & MB2 & MB3 & MB4 & [mm [MM1 MJ]] & _).
  assert (QP': s2 V_MEM64 Ⓠ[16 + BASE (s0 R_RSP)] = p1) by (rewrite <- QP, <- getmem_mod_l; f_equal; unfold BASE; mlia).
  assert (D1: s2 V_MEM64 Ⓑ[n + k + I ⊖ 1] = X m n (I + k - 1)).
  { rewrite <- getmem_mod_l. replace ((n + k + I ⊖ 1) mod 2^64) with ((n + (I + k - 1)) mod 2^64) by mlia.
    rewrite getmem_mod_l. exact (frame_byte m _ _ n (Ln + 1) (I + k - 1) SF RB OVn ltac:(lia)). }
  assert (C2: s2 V_MEM64 Ⓑ[n + jp + k] = X m n (jp + k)).
  { rewrite <- N.add_assoc. exact (frame_byte m _ _ n (Ln + 1) (jp + k) SF RB OVn ltac:(lia)). }
  assert (TWF: forall st, st V_MEM64 = s2 V_MEM64 -> st R_RSP = BASE (s0 R_RSP) -> twf s0 m h n Lh Ln st)
    by (intros st E1 E2; unfold twf; rewrite E1, E2; exact (conj SF (conj SL (conj eq_refl OK)))).
  repeat x64_step.
  all: rewrite ?D1, ?C2, ?QI, ?QP' in *.
  - (* equal, k = p *)
    apply N.ltb_lt in BC. apply N.eqb_eq in BC0. apply N.eqb_eq in BC1.
    destruct (ms_eq (X m n) Ln gtN order_gtN I jp k p mm MS ltac:(mlia) MM1 MJ BC0) as [[_ MS']|[KP _]]; [|lia].
    exists I, (jp + p), 1, p, I1, p1. split. exact MS'. split. reflexivity. split. rewrite BC1. mlia.
    split. reflexivity. split. reflexivity. split. exact MX1. split. exact PER1. split. exact P1. split. exact MIN1.
    split. first [reflexivity | exact QI]. split. first [reflexivity | exact QP'].
    split. reflexivity. split. reflexivity. split. exact R12.
    split. apply TWF; cb_reg; first [reflexivity | exact RSP]. split. exact TB. exact LNH.
  - (* equal, k < p *)
    apply N.ltb_lt in BC. apply N.eqb_eq in BC0. apply N.eqb_neq in BC1.
    destruct (ms_eq (X m n) Ln gtN order_gtN I jp k p mm MS ltac:(mlia) MM1 MJ BC0) as [[KP _]|[_ MS']]; [lia|].
    exists I, jp, (k + 1), p, I1, p1. split. exact MS'. split. reflexivity. split. reflexivity.
    split. mlia. split. reflexivity. split. exact MX1. split. exact PER1. split. exact P1. split. exact MIN1.
    split. first [reflexivity | exact QI]. split. first [reflexivity | exact QP'].
    split. reflexivity. split. reflexivity. split. exact R12.
    split. apply TWF; cb_reg; first [reflexivity | exact RSP]. split. exact TB. exact LNH.
  - (* keep: x (I+k-1) < x (jp+k) *)
    apply N.ltb_lt in BC. apply N.eqb_neq in BC0. apply N.ltb_lt in BC1.
    assert (LT: gtN (X m n (jp + k)) (X m n (I + k - 1))) by (unfold gtN; exact BC1).
    pose proof (ms_keep (X m n) Ln gtN order_gtN I jp k p mm MS ltac:(mlia) MM1 MJ LT) as MS'.
    exists I, (jp + k), 1, (jp + k + 1 - I), I1, p1. split. exact MS'. split. reflexivity. split. mlia.
    split. reflexivity. split. mlia. split. exact MX1. split. exact PER1. split. exact P1. split. exact MIN1.
    split. first [reflexivity | exact QI]. split. first [reflexivity | exact QP'].
    split. reflexivity. split. reflexivity. split. exact R12.
    split. apply TWF; cb_reg; first [reflexivity | exact RSP]. split. exact TB. exact LNH.
  - (* new candidate *)
    apply N.ltb_lt in BC. apply N.eqb_neq in BC0. apply N.ltb_ge in BC1.
    assert (LT: gtN (X m n (I + k - 1)) (X m n (jp + k))) by (unfold gtN; lia).
    pose proof (ms_new (X m n) Ln gtN order_gtN I jp k p mm MS ltac:(mlia) MM1 MJ LT) as MS'.
    exists (jp + 1), (jp + 1), 1, 1, I1, p1. split. exact MS'. split. mlia. split. mlia.
    split. reflexivity. split. reflexivity. split. exact MX1. split. exact PER1. split. exact P1. split. exact MIN1.
    split. first [reflexivity | exact QI]. split. first [reflexivity | exact QP'].
    split. reflexivity. split. reflexivity. split. exact R12.
    split. apply TWF; cb_reg; first [reflexivity | exact RSP]. split. exact TB. exact LNH.
  - (* exit; the > suffix starts later: i = I *)
    apply N.ltb_ge in BC.
    destruct (ms_exit (X m n) Ln gtN order_gtN I jp k p MS ltac:(mlia)) as (MX & PER & MIN).
    assert (IL: I < Ln) by apply MX.
    assert (I1L: I1 < Ln) by apply MX1.
    assert (II: I1 <= I) by (apply N.ltb_lt in BC0; mlia).
    exists I, p. split. exact IL. split. exact (critical_of (X m n) Ln gtN order_gtN I I1 MX MX1 II).
    split. lia. split. exact PER. split. exact MIN.
    split. reflexivity. split. reflexivity. split. reflexivity. split. apply N.mod_small; lia.
    split. apply N.mod_small; lia. split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
    split. reflexivity. split. exact R12.
    destruct (frame_local_store s0 m (s2 V_MEM64) (16 + BASE (s0 R_RSP)) 8 p RB
                ltac:(lia) ltac:(lia) ltac:(clear - RB; unfold BASE; mlia) SF SL) as [F1 S1].
    destruct (frame_local_store s0 m _ (BASE (s0 R_RSP)) 8 (I ⊖ 1) RB
                ltac:(lia) ltac:(lia) ltac:(clear - RB; unfold BASE; mlia) F1 S1) as [F2 S2].
    split. unfold twf. cb_reg. split. exact F2. split. exact S2. split. reflexivity. exact OK.
    split. apply tbl_store. intros o O1 O2 [i0 [j0 [I0 [J0 E0]]]]. clear - O1 O2 I0 J0 E0 RB. unfold BASE in *. mlia. apply tbl_store. intros o O1 O2 [i0 [j0 [I0 [J0 E0]]]]. clear - O1 O2 I0 J0 E0 RB. unfold BASE in *. mlia. exact TB. exact LNH.
  - (* exit; the < suffix starts at least as late: i = I1, p = p1 *)
    apply N.ltb_ge in BC.
    destruct (ms_exit (X m n) Ln gtN order_gtN I jp k p MS ltac:(mlia)) as (MX & PER & MIN).
    assert (IL: I < Ln) by apply MX.
    assert (I1L: I1 < Ln) by apply MX1.
    assert (II: I <= I1) by (apply N.ltb_ge in BC0; mlia).
    exists I1, p1. split. exact I1L. split. exact (critical_of (X m n) Ln ltN order_ltN I1 I MX1 MX II).
    split. exact P1. split. exact PER1. split. exact MIN1.
    split. reflexivity. split. reflexivity. split. reflexivity. split. mlia. split. mlia.
    split. first [reflexivity | exact QI]. split. first [reflexivity | exact QP'].
    split. first [reflexivity | exact QI]. split. first [reflexivity | exact QP'].
    split. reflexivity. split. exact R12.
    destruct (frame_local_store s0 m (s2 V_MEM64) (16 + BASE (s0 R_RSP)) 8 p1 RB
                ltac:(lia) ltac:(lia) ltac:(clear - RB; unfold BASE; mlia) SF SL) as [F1 S1].
    destruct (frame_local_store s0 m _ (BASE (s0 R_RSP)) 8 (I1 ⊖ 1) RB
                ltac:(lia) ltac:(lia) ltac:(clear - RB; unfold BASE; mlia) F1 S1) as [F2 S2].
    split. unfold twf. cb_reg. split. exact F2. split. exact S2. split. reflexivity. exact OK.
    split. apply tbl_store. intros o O1 O2 [i0 [j0 [I0 [J0 E0]]]]. clear - O1 O2 I0 J0 E0 RB. unfold BASE in *. mlia. apply tbl_store. intros o O1 O2 [i0 [j0 [I0 [J0 E0]]]]. clear - O1 O2 I0 J0 E0 RB. unfold BASE in *. mlia. exact TB. exact LNH.
Qed.
