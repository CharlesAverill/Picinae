(* memcpy -- the three shift-merge loops of memcpy_proof.v (musl x86_64; see there for the semantics,
   specification, provenance and input/output specification).  Written by Claude Opus 5.5
   (claude-opus-5-5) and checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.memcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_memcpy_sets
               CoqEtTu.lib.x64_bitrefl.
Require Import CoqEtTu.proofs.memcpy_inv.
Open Scope N.


Lemma m1_block: forall m1 M d s k n c i L, cp m1 M d s k -> k <= n -> nov d s n -> c + 20 <= n -> i + L <= 20 ->
  getmem 64 LittleE L m1 (s ⊕ (c + i)) = (getmem 64 LittleE 20 M (s + c) >> (8 * i)) mod 2^(8 * L).
Proof.
  intros m1 M d s k n c i L CP KN NOV C20 IL. rewrite getmem_mod_l.
  rewrite <- (cp_load m1 M d s k n L (s + (c + i)) (c + i) CP KN NOV) by (first [reflexivity | clear - C20 IL; lia]).
  rewrite N.add_assoc. apply block20, IL.
Qed.

(* the value stored by one iteration: w_i << sl | w_(i-1) >> sr, lane by lane, is the 16 bytes at offset o *)
Ltac split_ymm H w := match type of H with ?y mod _ = _ => rewrite (split_low y _ w H) end.

Ltac rg := reg; first [reflexivity | sexact].
(* st2 for a stepped state; leaves the bound and the copy relation *)
Ltac st2_tac := unfold st2; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))); [ | reg | rg | rg | rg | rg | rg | rg ].

Section Sh.
Variables (s0:store) (m d s n:N).
Hypotheses (RB: s0 R_RSP < 2^64) (OK: memcpy_ok d s n (s0 R_RSP)).

Ltac ok := destruct OK as (NOV & NDS & NSS & NB).

Lemma mid3: forall s1 t, models x64typctx s1 -> shloop 3 s0 m d s n s1 ->
  nextinv memcpy_amd64 (memcpy_invs s0 m d s n) memcpy_exit false ((Addr 0x123bf1, s1)::t).
Proof.
  intros s1 t MDL1 PRE. ok.
  destruct PRE as (k0 & q & j & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & JQ & QN & NQ & Q16 & J16 & RAX & RDX & RCX & R10 & RBX & R11 & R14 & X1).
  assert (NL: n < 9223372036854775808) by exact NB.
  x64_step. x64_step.
  - repeat x64_step. apply N.eqb_eq in BC.
    exists (k0 + 3 + q). rewrite N.mod_small in BC by (clear - KN NL; change (2^64) with 18446744073709551616; lia).
    split. st2_tac. clear - QN; lia. rewrite BC in CP. exact CP.
    split. addr. split. addr. split; [|clear - QN NQ; lia].
    clear - QN NL. unfold msub. change (2^64) with 18446744073709551616. lia.
  - repeat x64_step. apply N.eqb_neq in BC. rewrite N.mod_small in BC by (clear - KN NL; change (2^64) with 18446744073709551616; lia).
    assert (JL: j + 16 <= q) by (clear - JQ BC Q16 J16; lia).
    assert (C20: k0 + j + 20 <= n) by (clear - JL QN; lia).
    exists k0, q, j.
    split. st2_tac. exact KN. exact CP.
    split. exact JL. split. exact QN. split. exact NQ. split. exact Q16. split. exact J16.
    split. addr. split. addr. split. addr. split. sexact. split. sexact. split. sexact. split. sexact.
    assert (MB := fun i L => m1_block _ _ _ _ _ n (k0 + j) i L CP KN NOV C20).
    rewrite (MB 16 4), (MB 4 16) by (clear; lia).
    assert (MB0: forall L, L <= 20 -> getmem 64 LittleE L (pushed s0 m) (s ⊕ (k0 + j)) = (getmem 64 LittleE 20 (s1 V_MEM64) (s + (k0 + j)) >> 0) mod 2^(8 * L))
      by (intros L LL; pose proof (MB 0 L LL) as H; rewrite N.add_0_r in H; exact H).
    rewrite MB0 in X1 by (clear; lia). rewrite MB0 by (clear; lia).
    replace (4 + s + k0 + j) with (s + (k0 + j) + 4) by (clear; lia).
    replace (16 + s + k0 + j) with (s + (k0 + j) + 16) by (clear; lia).
    clear - X1. revert X1. generalize (s1 V_MEM64), (s + (k0 + j)), (s1 R_YMM1), (s1 R_YMM0).
    intros M a0 y1 y0 X1. shblock M a0. cbn [N.mul Pos.mul Pos.add Pos.succ] in X1.
    split. reflexivity. split; [|reflexivity].
    rewrite (split_low y1 _ 32 X1). clear X1. generalize (y1 >> 32), (getmem 64 LittleE 20 M a0). clear. intros yh B.
    bitrefl_eq.
Qed.

Lemma fin3: forall s1 t, models x64typctx s1 -> shmid 3 s0 m d s n s1 ->
  nextinv memcpy_amd64 (memcpy_invs s0 m d s n) memcpy_exit false ((Addr 0x123bdf, s1)::t).
Proof.
  intros s1 t MDL1 PRE. ok.
  destruct PRE as (k0 & q & j & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & JL & QN & NQ & Q16 & J16 & RAX & RDX & RCX & R10 & RBX & R11 & R14 & X1 & X0 & X2).
  assert (NL: n < 9223372036854775808) by exact NB.
  assert (C20: k0 + j + 20 <= n) by (clear - JL QN; lia).
  repeat x64_step.
  match goal with |- context [setmem 64 LittleE 16 (s1 V_MEM64) ?a ?v] =>
    replace (setmem 64 LittleE 16 (s1 V_MEM64) a v) with (setmem 64 LittleE 16 (s1 V_MEM64) a (s1 V_MEM64 Ⓧ[s + (k0 + j) + 3])) end.
  - exists k0, q, (j + 16).
    split. st2_tac. clear - C20; lia.
    eapply (cp_step _ _ _ _ _ _ (k0 + 3 + j) _ n 16 _ (s + (k0 + j) + 3) _ CP KN CP NOV NB);
      [reflexivity | clear; lia | clear - C20; lia | addr | addr | reflexivity].
    split. clear - JL; lia. split. exact QN. split. exact NQ. split. exact Q16.
    split. rewrite <- N.add_mod_idemp_r, N.add_0_r by discriminate. exact J16.
    split. addr. split. addr. split. sexact. split. sexact. split. sexact. split. sexact. split. sexact.
    replace (k0 + (j + 16)) with (k0 + j + 16) by (clear; lia). sexact.
  - apply setmem16.
    assert (MB := fun i L => m1_block _ _ _ _ _ n (k0 + j) i L CP KN NOV C20).
    assert (MB0: forall L, L <= 20 -> getmem 64 LittleE L (pushed s0 m) (s ⊕ (k0 + j)) = (getmem 64 LittleE 20 (s1 V_MEM64) (s + (k0 + j)) >> 0) mod 2^(8 * L))
      by (intros L LL; pose proof (MB 0 L LL) as H; rewrite N.add_0_r in H; exact H).
    rewrite MB0 in X0 by (clear; lia). rewrite (MB 4 16) in X2 by (clear; lia).
    clear - X0 X2. revert X0 X2. generalize (s1 V_MEM64), (s + (k0 + j)), (s1 R_YMM0), (s1 R_YMM2).
    intros M a0 y0 y2 X0 X2. shblock M a0. cbn [N.mul Pos.mul Pos.add Pos.succ] in X0, X2.
    rewrite (split_low y0 _ 128 X0), (split_low y2 _ 128 X2). clear X0 X2.
    generalize (y0 >> 128), (y2 >> 128), (getmem 64 LittleE 20 M a0). clear. intros h0 h2 B.
    bitrefl.
Qed.

Lemma mid2: forall s1 t, models x64typctx s1 -> shloop 2 s0 m d s n s1 ->
  nextinv memcpy_amd64 (memcpy_invs s0 m d s n) memcpy_exit false ((Addr 0x123cf1, s1)::t).
Proof.
  intros s1 t MDL1 PRE. ok.
  destruct PRE as (k0 & q & j & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & JQ & QN & NQ & Q16 & J16 & RAX & RDX & RCX & R10 & RBX & R11 & R14 & X1).
  assert (NL: n < 9223372036854775808) by exact NB.
  x64_step. x64_step.
  - repeat x64_step. apply N.eqb_eq in BC.
    exists (k0 + 2 + q). rewrite N.mod_small in BC by (clear - KN NL; change (2^64) with 18446744073709551616; lia).
    split. st2_tac. clear - QN; lia. rewrite BC in CP. exact CP.
    split. addr. split. addr. split; [|clear - QN NQ; lia].
    clear - QN NL. unfold msub. change (2^64) with 18446744073709551616. lia.
  - repeat x64_step. apply N.eqb_neq in BC. rewrite N.mod_small in BC by (clear - KN NL; change (2^64) with 18446744073709551616; lia).
    assert (JL: j + 16 <= q) by (clear - JQ BC Q16 J16; lia).
    assert (C20: k0 + j + 20 <= n) by (clear - JL QN; lia).
    exists k0, q, j.
    split. st2_tac. exact KN. exact CP.
    split. exact JL. split. exact QN. split. exact NQ. split. exact Q16. split. exact J16.
    split. addr. split. addr. split. addr. split. sexact. split. sexact. split. sexact. split. sexact.
    assert (MB := fun i L => m1_block _ _ _ _ _ n (k0 + j) i L CP KN NOV C20).
    rewrite (MB 16 4), (MB 4 16) by (clear; lia).
    assert (MB0: forall L, L <= 20 -> getmem 64 LittleE L (pushed s0 m) (s ⊕ (k0 + j)) = (getmem 64 LittleE 20 (s1 V_MEM64) (s + (k0 + j)) >> 0) mod 2^(8 * L))
      by (intros L LL; pose proof (MB 0 L LL) as H; rewrite N.add_0_r in H; exact H).
    rewrite MB0 in X1 by (clear; lia). rewrite MB0 by (clear; lia).
    replace (4 + s + k0 + j) with (s + (k0 + j) + 4) by (clear; lia).
    replace (16 + s + k0 + j) with (s + (k0 + j) + 16) by (clear; lia).
    clear - X1. revert X1. generalize (s1 V_MEM64), (s + (k0 + j)), (s1 R_YMM1), (s1 R_YMM0).
    intros M a0 y1 y0 X1. shblock M a0. cbn [N.mul Pos.mul Pos.add Pos.succ] in X1.
    split. reflexivity. split; [|reflexivity].
    rewrite (split_low y1 _ 32 X1). clear X1. generalize (y1 >> 32), (getmem 64 LittleE 20 M a0). clear. intros yh B.
    bitrefl_eq.
Qed.

Lemma fin2: forall s1 t, models x64typctx s1 -> shmid 2 s0 m d s n s1 ->
  nextinv memcpy_amd64 (memcpy_invs s0 m d s n) memcpy_exit false ((Addr 0x123cdf, s1)::t).
Proof.
  intros s1 t MDL1 PRE. ok.
  destruct PRE as (k0 & q & j & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & JL & QN & NQ & Q16 & J16 & RAX & RDX & RCX & R10 & RBX & R11 & R14 & X1 & X0 & X2).
  assert (NL: n < 9223372036854775808) by exact NB.
  assert (C20: k0 + j + 20 <= n) by (clear - JL QN; lia).
  repeat x64_step.
  match goal with |- context [setmem 64 LittleE 16 (s1 V_MEM64) ?a ?v] =>
    replace (setmem 64 LittleE 16 (s1 V_MEM64) a v) with (setmem 64 LittleE 16 (s1 V_MEM64) a (s1 V_MEM64 Ⓧ[s + (k0 + j) + 2])) end.
  - exists k0, q, (j + 16).
    split. st2_tac. clear - C20; lia.
    eapply (cp_step _ _ _ _ _ _ (k0 + 2 + j) _ n 16 _ (s + (k0 + j) + 2) _ CP KN CP NOV NB);
      [reflexivity | clear; lia | clear - C20; lia | addr | addr | reflexivity].
    split. clear - JL; lia. split. exact QN. split. exact NQ. split. exact Q16.
    split. rewrite <- N.add_mod_idemp_r, N.add_0_r by discriminate. exact J16.
    split. addr. split. addr. split. sexact. split. sexact. split. sexact. split. sexact. split. sexact.
    replace (k0 + (j + 16)) with (k0 + j + 16) by (clear; lia). sexact.
  - apply setmem16.
    assert (MB := fun i L => m1_block _ _ _ _ _ n (k0 + j) i L CP KN NOV C20).
    assert (MB0: forall L, L <= 20 -> getmem 64 LittleE L (pushed s0 m) (s ⊕ (k0 + j)) = (getmem 64 LittleE 20 (s1 V_MEM64) (s + (k0 + j)) >> 0) mod 2^(8 * L))
      by (intros L LL; pose proof (MB 0 L LL) as H; rewrite N.add_0_r in H; exact H).
    rewrite MB0 in X0 by (clear; lia). rewrite (MB 4 16) in X2 by (clear; lia).
    clear - X0 X2. revert X0 X2. generalize (s1 V_MEM64), (s + (k0 + j)), (s1 R_YMM0), (s1 R_YMM2).
    intros M a0 y0 y2 X0 X2. shblock M a0. cbn [N.mul Pos.mul Pos.add Pos.succ] in X0, X2.
    rewrite (split_low y0 _ 128 X0), (split_low y2 _ 128 X2). clear X0 X2.
    generalize (y0 >> 128), (y2 >> 128), (getmem 64 LittleE 20 M a0). clear. intros h0 h2 B.
    bitrefl.
Qed.

Lemma mid1: forall s1 t, models x64typctx s1 -> shloop 1 s0 m d s n s1 ->
  nextinv memcpy_amd64 (memcpy_invs s0 m d s n) memcpy_exit false ((Addr 0x123d71, s1)::t).
Proof.
  intros s1 t MDL1 PRE. ok.
  destruct PRE as (k0 & q & j & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & JQ & QN & NQ & Q16 & J16 & RAX & RDX & RCX & R10 & RBX & R11 & R14 & X1).
  assert (NL: n < 9223372036854775808) by exact NB.
  x64_step. x64_step.
  - repeat x64_step. apply N.eqb_eq in BC.
    exists (k0 + 1 + q). rewrite N.mod_small in BC by (clear - KN NL; change (2^64) with 18446744073709551616; lia).
    split. st2_tac. clear - QN; lia. rewrite BC in CP. exact CP.
    split. addr. split. addr. split; [|clear - QN NQ; lia].
    clear - QN NL. unfold msub. change (2^64) with 18446744073709551616. lia.
  - repeat x64_step. apply N.eqb_neq in BC. rewrite N.mod_small in BC by (clear - KN NL; change (2^64) with 18446744073709551616; lia).
    assert (JL: j + 16 <= q) by (clear - JQ BC Q16 J16; lia).
    assert (C20: k0 + j + 20 <= n) by (clear - JL QN; lia).
    exists k0, q, j.
    split. st2_tac. exact KN. exact CP.
    split. exact JL. split. exact QN. split. exact NQ. split. exact Q16. split. exact J16.
    split. addr. split. addr. split. addr. split. sexact. split. sexact. split. sexact. split. sexact.
    assert (MB := fun i L => m1_block _ _ _ _ _ n (k0 + j) i L CP KN NOV C20).
    rewrite (MB 16 4), (MB 4 16) by (clear; lia).
    assert (MB0: forall L, L <= 20 -> getmem 64 LittleE L (pushed s0 m) (s ⊕ (k0 + j)) = (getmem 64 LittleE 20 (s1 V_MEM64) (s + (k0 + j)) >> 0) mod 2^(8 * L))
      by (intros L LL; pose proof (MB 0 L LL) as H; rewrite N.add_0_r in H; exact H).
    rewrite MB0 in X1 by (clear; lia). rewrite MB0 by (clear; lia).
    replace (4 + s + k0 + j) with (s + (k0 + j) + 4) by (clear; lia).
    replace (16 + s + k0 + j) with (s + (k0 + j) + 16) by (clear; lia).
    clear - X1. revert X1. generalize (s1 V_MEM64), (s + (k0 + j)), (s1 R_YMM1), (s1 R_YMM0).
    intros M a0 y1 y0 X1. shblock M a0. cbn [N.mul Pos.mul Pos.add Pos.succ] in X1.
    split. reflexivity. split; [|reflexivity].
    rewrite (split_low y1 _ 32 X1). clear X1. generalize (y1 >> 32), (getmem 64 LittleE 20 M a0). clear. intros yh B.
    bitrefl_eq.
Qed.

Lemma fin1: forall s1 t, models x64typctx s1 -> shmid 1 s0 m d s n s1 ->
  nextinv memcpy_amd64 (memcpy_invs s0 m d s n) memcpy_exit false ((Addr 0x123d5f, s1)::t).
Proof.
  intros s1 t MDL1 PRE. ok.
  destruct PRE as (k0 & q & j & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & JL & QN & NQ & Q16 & J16 & RAX & RDX & RCX & R10 & RBX & R11 & R14 & X1 & X0 & X2).
  assert (NL: n < 9223372036854775808) by exact NB.
  assert (C20: k0 + j + 20 <= n) by (clear - JL QN; lia).
  repeat x64_step.
  match goal with |- context [setmem 64 LittleE 16 (s1 V_MEM64) ?a ?v] =>
    replace (setmem 64 LittleE 16 (s1 V_MEM64) a v) with (setmem 64 LittleE 16 (s1 V_MEM64) a (s1 V_MEM64 Ⓧ[s + (k0 + j) + 1])) end.
  - exists k0, q, (j + 16).
    split. st2_tac. clear - C20; lia.
    eapply (cp_step _ _ _ _ _ _ (k0 + 1 + j) _ n 16 _ (s + (k0 + j) + 1) _ CP KN CP NOV NB);
      [reflexivity | clear; lia | clear - C20; lia | addr | addr | reflexivity].
    split. clear - JL; lia. split. exact QN. split. exact NQ. split. exact Q16.
    split. rewrite <- N.add_mod_idemp_r, N.add_0_r by discriminate. exact J16.
    split. addr. split. addr. split. sexact. split. sexact. split. sexact. split. sexact. split. sexact.
    replace (k0 + (j + 16)) with (k0 + j + 16) by (clear; lia). sexact.
  - apply setmem16.
    assert (MB := fun i L => m1_block _ _ _ _ _ n (k0 + j) i L CP KN NOV C20).
    assert (MB0: forall L, L <= 20 -> getmem 64 LittleE L (pushed s0 m) (s ⊕ (k0 + j)) = (getmem 64 LittleE 20 (s1 V_MEM64) (s + (k0 + j)) >> 0) mod 2^(8 * L))
      by (intros L LL; pose proof (MB 0 L LL) as H; rewrite N.add_0_r in H; exact H).
    rewrite MB0 in X0 by (clear; lia). rewrite (MB 4 16) in X2 by (clear; lia).
    clear - X0 X2. revert X0 X2. generalize (s1 V_MEM64), (s + (k0 + j)), (s1 R_YMM0), (s1 R_YMM2).
    intros M a0 y0 y2 X0 X2. shblock M a0. cbn [N.mul Pos.mul Pos.add Pos.succ] in X0, X2.
    rewrite (split_low y0 _ 128 X0), (split_low y2 _ 128 X2). clear X0 X2.
    generalize (y0 >> 128), (y2 >> 128), (getmem 64 LittleE 20 M a0). clear. intros h0 h2 B.
    bitrefl.
Qed.

End Sh.
