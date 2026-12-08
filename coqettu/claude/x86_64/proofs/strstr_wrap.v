(* strstr -- the loops for needles of 2, 3 and 4 bytes (cases of strstr_proof.v).  Written by Claude
   Opus 5.5 (claude-opus-5-5) and checked by Rocq. *)
Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strstr_amd64 CoqEtTu.programs.strchr_amd64 CoqEtTu.programs.strchrnul_amd64
               CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.twoway_strstr_amd64
               CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_callback.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strchrnul_proof CoqEtTu.proofs.strchr_proof
               CoqEtTu.proofs.twoway_inv CoqEtTu.proofs.strstr_inv CoqEtTu.proofs.strstr_win.
Open Scope N.



Lemma ss_l2: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  (match ss_invs s0 m h n Lh Ln ((Addr 0x134a4d, s2)::nil) with Some P => P | None => False end) ->
  nextinv strstr_code (ss_invs s0 m h n Lh Ln) ss_exit false ((Addr 0x134a4d, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold ss_invs in PRE.
  destruct PRE as (c & LE & C1 & CL & NO & RAX & RSI & RDX & (SF & QN & RSP & CS & OK)).
  pose proof OK as (NH & ZH & NN & ZN & LB & LnB & OVh & OVn).
  assert (YC: s2 V_MEM64 Ⓑ[h + c] = Y m h c) by (apply (ss_byte s0 m h n Lh Ln); try assumption; [lia | reflexivity]).
  assert (YC1: c < Lh -> s2 V_MEM64 Ⓑ[1 + h + c] = Y m h (c + 1))
    by (intro H; apply (ss_byte s0 m h n Lh Ln); try assumption; [lia | f_equal; lia]).
  assert (YB: forall j, Y m h j < 2^8) by (intro; apply getmem_bound).
  assert (XB: forall j, X m n j < 2^8) by (intro; apply getmem_bound).
  repeat x64_step.
  all: rewrite ?YC in *.
  all: clear MDL1.
  - (* end of the haystack *)
    apply N.eqb_eq in BC.
    assert (CE: c = Lh) by (destruct (N.lt_ge_cases c Lh) as [H|H]; [exfalso; exact (NH c H BC) | lia]).
    split. right. split. reflexivity. intros a A. apply NO. lia.
    split. exact SF. split. apply N.mod_small, RB. callee_saved_tac.
  - (* the window matches *)
    apply N.eqb_neq in BC. apply N.eqb_eq in BC0.
    assert (CLt: c < Lh) by (destruct (N.lt_ge_cases c Lh) as [H|H]; [exact H | exfalso; apply BC; replace c with Lh by lia; exact ZH]).
    pose proof (YB (c - 1)). pose proof (YB c). pose proof (XB 0). pose proof (XB 1).
    assert (E: Y m h (c - 1) = X m n 0 /\ Y m h c = X m n 1).
    { clear - BC0 RDX H H0 H1 H2. unfold msub in BC0. change (2^16) with 65536 in *. change (2^8) with 256 in *. lia. }
    split. left. exists (c - 1). split. lia. split.
      intros j J. rewrite LE in J. destruct (N.eq_dec j 0) as [->|J0]. rewrite N.add_0_r. apply E.
      replace j with 1 by lia. replace (c - 1 + 1) with c by (clear - C1; lia). apply E.
      split. intros a A. apply NO. lia. clear - C1. mlia.
    split. exact SF. split. apply N.mod_small, RB. callee_saved_tac.
  - (* no match: next window *)
    apply N.eqb_neq in BC. apply N.eqb_neq in BC0.
    assert (CLt: c < Lh) by (destruct (N.lt_ge_cases c Lh) as [H|H]; [exact H | exfalso; apply BC; replace c with Lh by lia; exact ZH]).
    rewrite (YC1 CLt) in *.
    pose proof (YB (c - 1)). pose proof (YB c). pose proof (XB 0). pose proof (XB 1).
    exists (c + 1). split. exact LE. split. lia. split. lia.
    split.
    { intros q Q. destruct (N.lt_ge_cases (q + 1) c) as [H'|H']. apply NO, H'.
      replace q with (c - 1) by (clear - Q H' C1; lia). intro OC. apply BC0.
      assert (O0: Y m h (c - 1) = X m n 0) by (rewrite <- (N.add_0_r (c - 1)); apply OC; clear - LE; lia).
      assert (O1: Y m h c = X m n 1) by (replace c with (c - 1 + 1) at 1 by (clear - C1; lia); apply OC; clear - LE; lia).
      clear - RDX O0 O1 H H0 H1 H2. unfold msub. change (2^16) with 65536 in *. change (2^8) with 256 in *. lia. }
    split. clear - C1. mlia. split. reflexivity.
    split. rewrite win16 by apply YB. replace (c + 1 - 1) with c by lia.
      clear - RDX H H0. change (2^16) with 65536 in *. change (2^8) with 256 in *. lia.
    unfold ssf. cb_reg. split. exact SF. split. exact QN. split. exact RSP. split. callee_saved_tac. exact OK.
Qed.

Lemma ss_l3: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  (match ss_invs s0 m h n Lh Ln ((Addr 0x134aad, s2)::nil) with Some P => P | None => False end) ->
  nextinv strstr_code (ss_invs s0 m h n Lh Ln) ss_exit false ((Addr 0x134aad, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold ss_invs in PRE.
  destruct PRE as (c & LE & C1 & CL & NO & RAX & RSI & RDX & (SF & QN & RSP & CS & OK)).
  pose proof OK as (NH & ZH & NN & ZN & LB & LnB & OVh & OVn).
  assert (YC: s2 V_MEM64 Ⓑ[h + c] = Y m h c) by (apply (ss_byte s0 m h n Lh Ln); try assumption; [lia | reflexivity]).
  assert (YC1: c < Lh -> s2 V_MEM64 Ⓑ[1 + h + c] = Y m h (c + 1))
    by (intro HC; apply (ss_byte s0 m h n Lh Ln); try assumption; [lia | f_equal; lia]).
  assert (YB: forall j, Y m h j < 2^8) by (intro; apply getmem_bound).
  assert (XB: forall j, X m n j < 2^8) by (intro; apply getmem_bound).
  repeat x64_step.
  all: rewrite ?YC in *.
  all: clear MDL1.
  - (* end of the haystack *)
    apply N.eqb_eq in BC.
    assert (CE: c = Lh) by (destruct (N.lt_ge_cases c Lh) as [HC|HC]; [exfalso; exact (NH c HC BC) | lia]).
    split. right. split. reflexivity. intros a A. apply NO. lia.
    split. exact SF. split. apply N.mod_small, RB. callee_saved_tac.
  - (* the window matches *)
    apply N.eqb_neq in BC. apply N.eqb_eq in BC0.
    assert (CLt: c < Lh) by (destruct (N.lt_ge_cases c Lh) as [HC|HC]; [exact HC | exfalso; apply BC; replace c with Lh by lia; exact ZH]).
    pose proof (YB (c - 2)). pose proof (YB (c - 1)). pose proof (YB c). pose proof (XB 0). pose proof (XB 1). pose proof (XB 2).
    assert (E: Y m h (c - 2) = X m n 0 /\ Y m h (c - 1) = X m n 1 /\ Y m h c = X m n 2).
    { clear - BC0 RDX RSI H H0 H1 H2 H3 H4. unfold msub in BC0. change (2^32) with 4294967296 in *. change (2^24) with 16777216 in *.
      change (2^16) with 65536 in *. change (2^8) with 256 in *. lia. }
    split. left. exists (c - 2). split. lia. split.
      intros j J. rewrite LE in J.
      destruct (N.eq_dec j 0) as [->|J0]. rewrite N.add_0_r. apply E.
      destruct (N.eq_dec j 1) as [->|J1]. replace (c - 2 + 1) with (c - 1) by (clear - C1; lia). apply E.
      replace j with 2 by lia. replace (c - 2 + 2) with c by (clear - C1; lia). apply E.
      split. intros a A. apply NO. lia. clear - C1. mlia.
    split. exact SF. split. apply N.mod_small, RB. callee_saved_tac.
  - (* no match: next window *)
    apply N.eqb_neq in BC. apply N.eqb_neq in BC0.
    assert (CLt: c < Lh) by (destruct (N.lt_ge_cases c Lh) as [HC|HC]; [exact HC | exfalso; apply BC; replace c with Lh by lia; exact ZH]).
    rewrite (YC1 CLt) in *.
    pose proof (YB (c - 2)). pose proof (YB (c - 1)). pose proof (YB c). pose proof (XB 0). pose proof (XB 1). pose proof (XB 2).
    exists (c + 1). split. exact LE. split. lia. split. lia.
    split.
    { intros q Q. destruct (N.lt_ge_cases (q + 2) c) as [H'|H']. apply NO, H'.
      replace q with (c - 2) by (clear - Q H' C1; lia). intro OC. apply BC0.
      assert (O0: Y m h (c - 2) = X m n 0) by (replace (c - 2) with (c - 2 + 0) by (clear - C1; lia); apply OC; clear - LE; lia).
      assert (O1: Y m h (c - 1) = X m n 1) by (replace (c - 1) with (c - 2 + 1) by (clear - C1; lia); apply OC; clear - LE; lia).
      assert (O2: Y m h c = X m n 2) by (replace c with (c - 2 + 2) at 1 by (clear - C1; lia); apply OC; clear - LE; lia).
      clear - RDX RSI O0 O1 O2 H H0 H1 H2 H3 H4. unfold msub. change (2^32) with 4294967296 in *. change (2^24) with 16777216 in *.
      change (2^16) with 65536 in *. change (2^8) with 256 in *. lia. }
    split. clear - C1. mlia. split. reflexivity.
    split. replace (Y m h (c - 1) * 2 ^ 16 + Y m h c * 2 ^ 8) with ((Y m h (c - 1) * 2 ^ 8 + Y m h c) * 2 ^ 8) by (change (2^16) with 65536; change (2^8) with 256; lia).
      rewrite lor_low8 by apply YB. rewrite N.shiftl_mul_pow2. pose proof (YB (c + 1)) as Hc1.
      replace (c + 1 - 2) with (c - 1) by lia. replace (c + 1 - 1) with c by lia.
      clear - H0 H1 Hc1. change (2^32) with 4294967296 in *. change (2^24) with 16777216 in *. change (2^16) with 65536 in *.
      change (2^8) with 256 in *. lia.
    unfold ssf. cb_reg. split. exact SF. split. exact QN. split. exact RSP. split. callee_saved_tac. exact OK.
Qed.

Lemma ss_l4: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  (match ss_invs s0 m h n Lh Ln ((Addr 0x134aed, s2)::nil) with Some P => P | None => False end) ->
  nextinv strstr_code (ss_invs s0 m h n Lh Ln) ss_exit false ((Addr 0x134aed, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold ss_invs in PRE.
  destruct PRE as (c & LE & C1 & CL & NO & RAX & RSI & RDX & (SF & QN & RSP & CS & OK)).
  pose proof OK as (NH & ZH & NN & ZN & LB & LnB & OVh & OVn).
  assert (YC: s2 V_MEM64 Ⓑ[h + c] = Y m h c) by (apply (ss_byte s0 m h n Lh Ln); try assumption; [lia | reflexivity]).
  assert (YC1: c < Lh -> s2 V_MEM64 Ⓑ[1 + h + c] = Y m h (c + 1))
    by (intro HC; apply (ss_byte s0 m h n Lh Ln); try assumption; [lia | f_equal; lia]).
  assert (YB: forall j, Y m h j < 2^8) by (intro; apply getmem_bound).
  assert (XB: forall j, X m n j < 2^8) by (intro; apply getmem_bound).
  repeat x64_step.
  all: rewrite ?YC in *.
  all: clear MDL1.
  - (* end of the haystack *)
    apply N.eqb_eq in BC.
    assert (CE: c = Lh) by (destruct (N.lt_ge_cases c Lh) as [HC|HC]; [exfalso; exact (NH c HC BC) | lia]).
    split. right. split. reflexivity. intros a A. apply NO. lia.
    split. exact SF. split. apply N.mod_small, RB. callee_saved_tac.
  - (* the window matches *)
    apply N.eqb_neq in BC. apply N.eqb_eq in BC0.
    assert (CLt: c < Lh) by (destruct (N.lt_ge_cases c Lh) as [HC|HC]; [exact HC | exfalso; apply BC; replace c with Lh by lia; exact ZH]).
    pose proof (YB (c - 3)). pose proof (YB (c - 2)). pose proof (YB (c - 1)). pose proof (YB c). pose proof (XB 0). pose proof (XB 1). pose proof (XB 2). pose proof (XB 3).
    assert (E: Y m h (c - 3) = X m n 0 /\ Y m h (c - 2) = X m n 1 /\ Y m h (c - 1) = X m n 2 /\ Y m h c = X m n 3).
    { clear - BC0 RDX RSI H H0 H1 H2 H3 H4 H5 H6. unfold msub in BC0. change (2^32) with 4294967296 in *. change (2^24) with 16777216 in *.
      change (2^16) with 65536 in *. change (2^8) with 256 in *. lia. }
    split. left. exists (c - 3). split. lia. split.
      intros j J. rewrite LE in J.
      destruct (N.eq_dec j 0) as [->|J0]. rewrite N.add_0_r. apply E.
      destruct (N.eq_dec j 1) as [->|J1]. replace (c - 3 + 1) with (c - 2) by (clear - C1; lia). apply E.
      destruct (N.eq_dec j 2) as [->|J2]. replace (c - 3 + 2) with (c - 1) by (clear - C1; lia). apply E.
      replace j with 3 by lia. replace (c - 3 + 3) with c by (clear - C1; lia). apply E.
      split. intros a A. apply NO. lia. clear - C1. mlia.
    split. exact SF. split. apply N.mod_small, RB. callee_saved_tac.
  - (* no match: next window *)
    apply N.eqb_neq in BC. apply N.eqb_neq in BC0.
    assert (CLt: c < Lh) by (destruct (N.lt_ge_cases c Lh) as [HC|HC]; [exact HC | exfalso; apply BC; replace c with Lh by lia; exact ZH]).
    rewrite (YC1 CLt) in *.
    pose proof (YB (c - 3)). pose proof (YB (c - 2)). pose proof (YB (c - 1)). pose proof (YB c). pose proof (XB 0). pose proof (XB 1). pose proof (XB 2). pose proof (XB 3).
    exists (c + 1). split. exact LE. split. lia. split. lia.
    split.
    { intros q Q. destruct (N.lt_ge_cases (q + 3) c) as [H'|H']. apply NO, H'.
      replace q with (c - 3) by (clear - Q H' C1; lia). intro OC. apply BC0.
      assert (O0: Y m h (c - 3) = X m n 0) by (replace (c - 3) with (c - 3 + 0) by (clear - C1; lia); apply OC; clear - LE; lia).
      assert (O1: Y m h (c - 2) = X m n 1) by (replace (c - 2) with (c - 3 + 1) by (clear - C1; lia); apply OC; clear - LE; lia).
      assert (O2: Y m h (c - 1) = X m n 2) by (replace (c - 1) with (c - 3 + 2) by (clear - C1; lia); apply OC; clear - LE; lia).
      assert (O3: Y m h c = X m n 3) by (replace c with (c - 3 + 3) at 1 by (clear - C1; lia); apply OC; clear - LE; lia).
      clear - RDX RSI O0 O1 O2 O3 H H0 H1 H2 H3 H4 H5 H6. unfold msub. change (2^32) with 4294967296 in *. change (2^24) with 16777216 in *.
      change (2^16) with 65536 in *. change (2^8) with 256 in *. lia. }
    split. clear - C1. mlia. split. reflexivity.
    split. rewrite sum8 by apply YB. pose proof (YB (c + 1)) as Hc1.
      replace (c + 1 - 3) with (c - 2) by lia. replace (c + 1 - 2) with (c - 1) by lia. replace (c + 1 - 1) with c by lia.
      clear - H0 H1 H2 Hc1. change (2^32) with 4294967296 in *. change (2^24) with 16777216 in *. change (2^16) with 65536 in *.
      change (2^8) with 256 in *. lia.
    unfold ssf. cb_reg. split. exact SF. split. exact QN. split. exact RSP. split. callee_saved_tac. exact OK.
Qed.
