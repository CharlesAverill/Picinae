(* twoway_strstr -- the right- and left-half comparisons (cases of twoway_proof.v).  Written by Claude Opus 5.5
   (claude-opus-5-5) and checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.twoway_strstr_amd64 CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_callback CoqEtTu.lib.twoway_words.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.memcmp_proof CoqEtTu.proofs.memchr_proof
               CoqEtTu.proofs.twoway_inv CoqEtTu.proofs.twoway_search CoqEtTu.proofs.twoway_mem.
Open Scope N.



Lemma tw_right: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  PRE_AT s0 m h n Lh Ln 0x124864 s2 ->
  nextinv twoway_code (tw_invs s0 m h n Lh Ln) tw_exit false ((Addr 0x124864, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold PRE_AT, tw_invs in PRE.
  destruct PRE as (i & p & mem0 & a & zo & mem & k & SR & AL & IK & MK & KL & RAX & MT).
  pose proof SR as ((SF & SL & RSP & OK) & ST & AZ & ZL & NO & MO & TB & LNH & QI & QG & QP & QM & R12 & R14 & R13 & RBX & RBP & R15).
  pose proof OK as (NH & ZH & NN & ZN & LN0 & LB & LnB & OVh & OVn).
  pose proof ST as (IL & CR & P0 & PL & _).
  assert (XK: s2 V_MEM64 Ⓑ[n + k] = X m n k) by (apply (x_byte s0 m h n Lh Ln); try assumption; reflexivity).
  assert (YK: s2 V_MEM64 Ⓑ[h + a + k] = Y m h (a + k)) by (apply (y_byte s0 m h n Lh Ln); try assumption; [lia | f_equal; lia]).
  repeat x64_step.
  all: rewrite ?XK, ?YK, ?QI in *.
  all: clear MDL1.
  - (* n[k] = 0: the right half matched; compare the left half from i down *)
    apply N.eqb_eq in BC.
    assert (KE: k = Ln) by (destruct (N.lt_ge_cases k Ln) as [H|H]; [exfalso; exact (NN k H BC) | lia]).
    exists i, p, mem0, a, zo, mem, i. split. eapply srch_upd; try exact SR; cb_reg; first [reflexivity | assumption | lia].
    split. exact AL. split. lia. split. reflexivity. split. intros j J1 J2. apply MT; lia. intros j J1 J2. lia.
  - (* equal letters: k + 1 *)
    apply N.eqb_neq in BC. apply N.eqb_eq in BC0.
    assert (KL': k < Ln) by (destruct (N.lt_ge_cases k Ln) as [H|H]; [exact H | exfalso; apply BC; replace k with Ln by lia; exact ZN]).
    exists i, p, mem0, a, zo, mem, (k + 1). split. eapply srch_upd; try exact SR; cb_reg; first [reflexivity | assumption | lia].
    split. exact AL. split. lia. split. lia. split. lia. split. mlia.
    intros j J1 J2. destruct (N.eq_dec j k) as [->|NE]. symmetry. exact BC0. apply MT; lia.
  - (* mismatch at k: shift k - ms *)
    apply N.eqb_neq in BC. apply N.eqb_neq in BC0.
    assert (KL': k < Ln) by (destruct (N.lt_ge_cases k Ln) as [H|H]; [exact H | exfalso; apply BC; replace k with Ln by lia; exact ZN]).
    exists i, p, mem0, (a + (k - i + 1)), zo, 0. eapply srch_upd; try exact SR.
    + lia.
    + exact ZL.
    + intros a'' A''. destruct (N.lt_ge_cases a'' a) as [H|H]. apply NO, H.
      destruct (N.eq_dec a'' a) as [->|NE].
      * intro OC. apply BC0. symmetry. apply OC, KL'.
      * replace a'' with (a + (a'' - a)) by lia.
        apply (shift_right (X m n) Ln (Y m h) i CR IL a k IK KL' MT); [intro E; apply BC0; symmetry; exact E | lia | lia].
    + left. reflexivity.
    + cb_reg. reflexivity.
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. clear - IK KL' LnB. mlia.
    + cb_reg. reflexivity.
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
Qed.

Lemma tw_left: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  PRE_AT s0 m h n Lh Ln 0x1248a0 s2 ->
  nextinv twoway_code (tw_invs s0 m h n Lh Ln) tw_exit false ((Addr 0x1248a0, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold PRE_AT, tw_invs in PRE.
  destruct PRE as (i & p & mem0 & a & zo & mem & k & SR & AL & KI & RAX & RM & MT).
  pose proof SR as ((SF & SL & RSP & OK) & ST & AZ & ZL & NO & MO & TB & LNH & QI & QG & QP & QM & R12 & R14 & R13 & RBX & RBP & R15).
  pose proof OK as (NH & ZH & NN & ZN & LN0 & LB & LnB & OVh & OVn).
  pose proof ST as (IL & CR & P0 & PL & STc).
  assert (QP': s2 V_MEM64 Ⓠ[16 + BASE (s0 R_RSP)] = p) by (rewrite <- QP, <- getmem_mod_l; f_equal; clear - RB; unfold BASE; mlia).
  assert (QM': s2 V_MEM64 Ⓠ[24 + BASE (s0 R_RSP)] = mem0) by (rewrite <- QM, <- getmem_mod_l; f_equal; clear - RB; unfold BASE; mlia).
  assert (XK: 0 < k -> s2 V_MEM64 Ⓑ[n + k ⊖ 1] = X m n (k - 1))
    by (intro K0; apply (x_byte s0 m h n Lh Ln); try assumption; [lia | clear - K0; mlia]).
  assert (YK: 0 < k -> s2 V_MEM64 Ⓑ[h + a + k ⊖ 1] = Y m h (a + (k - 1)))
    by (intro K0; apply (y_byte s0 m h n Lh Ln); try assumption; [lia | clear - K0; mlia]).
  (* the remembered prefix *)
  assert (MP: forall j, j < mem -> Y m h (a + j) = X m n j).
  { intros j J. destruct MO as [M0|(M1 & M2 & M3 & M4 & M5)]. lia.
    assert (E: mem = Ln - p) by (destruct STc as [(_ & _ & _ & E)|(_ & _ & _ & _ & _ & _ & E)]; lia).
    pose proof (mem_after_shift (X m n) Ln (Y m h) i CR IL (a - p) p M5 P0 PL M4 j ltac:(lia)) as E2.
    replace (a - p + p + j) with (a + j) in E2 by lia. exact E2. }
  repeat x64_step.
  all: clear MDL1.
  - (* equal letters: k - 1 *)
    apply N.ltb_lt in BC. rewrite (XK ltac:(lia)), (YK ltac:(lia)) in BC0. apply N.eqb_eq in BC0.
    exists i, p, mem0, a, zo, mem, (k - 1). split. eapply srch_upd; try exact SR; cb_reg; first [reflexivity | assumption | lia].
    split. exact AL. split. lia. split. clear - BC KI IL LnB. mlia. split. exact RM.
    intros j J1 J2. destruct (N.eq_dec j (k - 1)) as [->|NE]. symmetry. exact BC0. apply MT; lia.
  - (* mismatch at k - 1: shift p *)
    apply N.ltb_lt in BC. rewrite (XK ltac:(lia)), (YK ltac:(lia)) in BC0. apply N.eqb_neq in BC0.
    rewrite ?QP', ?QM' in *.
    assert (NOA: ~ occ_at m h n Ln a) by (intro OC; apply BC0; symmetry; apply OC; lia).
    destruct STc as [(PP & PI & MIN & E0)|(p0 & P00 & PV & MIN & NP & I1 & PE & E0)].
    + exists i, p, mem0, (a + p), zo, mem0. eapply srch_upd; try exact SR.
      * lia.
      * exact ZL.
      * intros a'' A''. destruct (N.lt_ge_cases a'' a) as [H|H]. apply NO, H.
        destruct (N.eq_dec a'' a) as [->|NE]. exact NOA.
        replace a'' with (a + (a'' - a)) by lia.
        apply (shift_periodic (X m n) Ln (Y m h) i CR IL a p P0 PI MIN RM); lia.
      * destruct (N.eq_dec mem0 0) as [Z|Z]. left. exact Z.
        right. split. reflexivity. split. lia. split. lia. split. replace (a + p - p) with a by lia. exact RM. exact PP.
      * cb_reg. reflexivity.
      * cb_reg. first [reflexivity | assumption].
      * cb_reg. first [reflexivity | assumption].
      * cb_reg. clear - LnB PL. mlia.
      * cb_reg. reflexivity.
      * cb_reg. first [reflexivity | assumption].
      * cb_reg. first [reflexivity | assumption].
      * cb_reg. first [reflexivity | assumption].
    + exists i, p, mem0, (a + p), zo, mem0. eapply srch_upd; try exact SR.
      * lia.
      * exact ZL.
      * intros a'' A''. destruct (N.lt_ge_cases a'' a) as [H|H]. apply NO, H.
        destruct (N.eq_dec a'' a) as [->|NE]. exact NOA.
        replace a'' with (a + (a'' - a)) by lia.
        apply (shift_nonperiodic (X m n) Ln (Y m h) i CR IL a p0 P00 PV MIN NP RM); lia.
      * left. exact E0.
      * cb_reg. reflexivity.
      * cb_reg. first [reflexivity | assumption].
      * cb_reg. first [reflexivity | assumption].
      * cb_reg. clear - LnB PL. mlia.
      * cb_reg. reflexivity.
      * cb_reg. first [reflexivity | assumption].
      * cb_reg. first [reflexivity | assumption].
      * cb_reg. first [reflexivity | assumption].
  - (* mem >= k: the whole needle matched at a *)
    apply N.ltb_ge in BC.
    split.
    + left. exists a. split. lia. split.
      * intros j J. destruct (N.lt_ge_cases j k) as [H|H]. apply MP. lia.
        destruct (N.lt_ge_cases j i) as [H'|H']. apply MT; lia. apply RM; lia.
      * split. exact NO. reflexivity.
    + split. exact SF. split. apply epi_rsp, RB. epi_cs RB SL.
Qed.
