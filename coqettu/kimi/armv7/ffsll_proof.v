(* ffsll -- find the least significant set bit in a 64-bit register pair

   Input: R0 is the low word and R1 the high word.  Output at BX LR is zero
   for a zero pair, the low-word ffs result when R0 is nonzero, and 32 plus
   the high-word ffs result otherwise.  Memory, SP, LR, and callee-saved
   registers are preserved.

   Binary: coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
   sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
   ffsll at lifted entry 0x5083c.  Ghidra 12.0 + pcode2coq.
   Specification and proof by Kimi, machine-checked by Rocq.  The proof stops
   before BX LR because its ISA-mode-switch userop is unmodeled.
 *)

From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_common armv7_bitrev ffsll_armv7.
Import ARM7Notations.
Open Scope N.

Definition ffsll_entry : addr := 0x5083c.

Definition ffsll_result (lo hi : N) : N :=
  if lo =? 0 then if hi =? 0 then 0 else 32 + N.size (lowbit32 hi)
  else N.size (lowbit32 lo).

Definition ffsll_frame (s0 s : store) : Prop :=
  s V_MEM32 = s0 V_MEM32 /\ s R_SP = s0 R_SP /\ s R_LR = s0 R_LR.

Definition ffsll_or_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R1 = s0 R_R1 /\
  s R_ZF = (if N.lor (s0 R_R0) (s0 R_R1) =? 0 then 1 else 0) /\
  ffsll_frame s0 s.

Definition ffsll_nonzero_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R1 = s0 R_R1 /\
  N.lor (s0 R_R0) (s0 R_R1) <> 0 /\ ffsll_frame s0 s.

Definition ffsll_high_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R1 = s0 R_R1 /\
  s0 R_R0 = 0 /\ s0 R_R1 <> 0 /\ ffsll_frame s0 s.

Definition ffsll_low_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R1 = s0 R_R1 /\
  s0 R_R0 <> 0 /\ ffsll_frame s0 s.

Definition ffsll_high_rev_post (s0 s : store) : Prop :=
  s R_R1 = revn 32 (s0 R_R1) /\
  s0 R_R0 = 0 /\ s0 R_R1 <> 0 /\ ffsll_frame s0 s.

Definition ffsll_high_clz_post (s0 s : store) : Prop :=
  s R_R1 = 32 - N.size (revn 32 (s0 R_R1)) /\
  s0 R_R0 = 0 /\ s0 R_R1 <> 0 /\ ffsll_frame s0 s.

Definition ffsll_low_rev_post (s0 s : store) : Prop :=
  s R_R0 = revn 32 (s0 R_R0) /\
  s0 R_R0 <> 0 /\ ffsll_frame s0 s.

Definition ffsll_low_clz_post (s0 s : store) : Prop :=
  s R_R0 = 32 - N.size (revn 32 (s0 R_R0)) /\
  s0 R_R0 <> 0 /\ ffsll_frame s0 s.

Definition ffsll_join_post (s0 s : store) : Prop :=
  ((s R_R0 = 32 + (32 - N.size (revn 32 (s0 R_R1))) /\
    s0 R_R0 = 0 /\ s0 R_R1 <> 0) \/
   (s R_R0 = 32 - N.size (revn 32 (s0 R_R0)) /\ s0 R_R0 <> 0)) /\
  ffsll_frame s0 s.

Definition ffsll_zero_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s0 R_R0 = 0 /\ s0 R_R1 = 0 /\ ffsll_frame s0 s.

Definition ffsll_post (s0 s : store) : Prop :=
  s R_R0 = ffsll_result (s0 R_R0) (s0 R_R1) /\ ffsll_frame s0 s.

Definition ffsll_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x5083c => Some (s = s0)
      | 0x50840 => Some (ffsll_or_post s0 s)
      | 0x50842 => Some (ffsll_nonzero_post s0 s)
      | 0x50844 => Some (ffsll_high_post s0 s)
      | 0x50848 => Some (ffsll_high_rev_post s0 s)
      | 0x5084c => Some (ffsll_high_clz_post s0 s)
      | 0x50850 => Some (ffsll_join_post s0 s)
      | 0x50852 => Some (ffsll_post s0 s)
      | 0x50854 => Some (ffsll_low_post s0 s)
      | 0x50858 => Some (ffsll_low_rev_post s0 s)
      | 0x5085c => Some (ffsll_low_clz_post s0 s)
      | 0x5085e => Some (ffsll_zero_post s0 s)
      | 0x50860 => Some (ffsll_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition ffsll_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => (a =? 0x50852) || (a =? 0x50860)
  | _ => false
  end.

Theorem ffsll_nwc : forall s1 s2, ffsll_armv7 s1 = ffsll_armv7 s2.
Proof. reflexivity. Qed.

Theorem ffsll_welltyped : welltyped_prog arm7typctx ffsll_armv7.
Proof. exact welltyped. Qed.

Theorem ffsll_preserves_memory :
  forall_endstates ffsll_armv7 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ffsll_preserves_lr :
  forall_endstates ffsll_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ffsll_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates ffsll_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Lemma ffsll_lor_bound (a b : N) (HA : a < 2^32) (HB : b < 2^32) :
  N.lor a b < 2^32.
Proof.
  assert (HLA : N.log2 a < 32).
  { destruct a; [cbn; lia|]. apply N.log2_lt_pow2; lia. }
  assert (HLB : N.log2 b < 32).
  { destruct b; [cbn; lia|]. apply N.log2_lt_pow2; lia. }
  destruct (N.lor a b) eqn:HL; [cbn; lia|].
  rewrite <- HL. apply (proj2 (N.log2_lt_pow2 (N.lor a b) 32 ltac:(lia))).
  rewrite N.log2_lor. lia.
Qed.

Theorem ffsll_correct :
  forall prog (EXT : prog_subset ffsll_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr ffsll_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (ffsll_invs s0) ffsll_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL.
  pose proof (models_var R_R0 MDL) as P0.
  pose proof (models_var R_R1 MDL) as P1.
  eapply satisfies_all_pmono with (p1 := ffsll_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold ffsll_invs.
    repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [x1 s1] t1 START. rewrite ENTRY in START.
    clear - s0 MDL P0 P1 START.
    rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
    apply prove_invs.
    + simpl. rewrite ENTRY. arm7_step. reflexivity.
    + intros.
      erewrite startof_prefix in ENTRY; try eassumption.
      eapply models_at_invariant; try eassumption.
        apply ffsll_welltyped.
      intro MDL1.
      clear - PRE MDL1 P0 P1.
      destruct_inv 32 PRE.

      * simpl in PRE. subst s0. arm7_step.
        unfold ffsll_or_post, ffsll_frame.
        elimstore. repeat split; psimpl; try reflexivity.

      * unfold ffsll_or_post, ffsll_frame in PRE.
        destruct PRE as (R0 & R1 & ZF & MEM & SP & LR).
        arm7_step.
        -- assert (HZ : N.lor (s0 R_R0) (s0 R_R1) = 0).
           { destruct (N.lor (s0 R_R0) (s0 R_R1) =? 0) eqn:E; try discriminate.
             apply N.eqb_eq. exact E. }
           apply N.lor_eq_0_iff in HZ.
           destruct HZ as (L0 & H0).
           unfold ffsll_zero_post, ffsll_frame.
           elimstore. repeat split; assumption.
        -- assert (HZ : N.lor (s0 R_R0) (s0 R_R1) <> 0).
           { destruct (N.lor (s0 R_R0) (s0 R_R1) =? 0) eqn:E; try discriminate.
             apply N.eqb_neq. exact E. }
           unfold ffsll_nonzero_post, ffsll_frame.
           elimstore. repeat split; assumption.

      * unfold ffsll_nonzero_post, ffsll_frame in PRE.
        destruct PRE as (R0 & R1 & NZ & MEM & SP & LR).
        arm7_step.
        -- assert (LNZ : s0 R_R0 <> 0).
           { destruct (s0 R_R0 =? 0) eqn:E; try discriminate.
             apply N.eqb_neq. exact E. }
           unfold ffsll_low_post, ffsll_frame.
           elimstore. repeat split; assumption.
        -- assert (L0 : s0 R_R0 = 0).
           { destruct (s0 R_R0 =? 0) eqn:E; try discriminate.
             apply N.eqb_eq. exact E. }
           assert (HH : s0 R_R1 <> 0).
           { intro H. apply NZ. rewrite L0, H. reflexivity. }
           unfold ffsll_high_post, ffsll_frame.
           elimstore. repeat split; assumption.

      * unfold ffsll_high_post, ffsll_frame in PRE.
        destruct PRE as (R0 & R1 & L0 & HNZ & MEM & SP & LR).
        abstract (
          eapply NIStep; [reflexivity|reflexivity|]; ISA_symbolic_interp;
          arm7_step; unfold ffsll_high_rev_post, ffsll_frame;
          elimstore; repeat split; try assumption;
          change (rbit32e (s0 R_R1) = revn 32 (s0 R_R1)); apply rbit32e_eq).

      * unfold ffsll_high_rev_post, ffsll_frame in PRE.
        destruct PRE as (R1 & L0 & HNZ & MEM & SP & LR).
        assert (HR : 0 < revn 32 (s0 R_R1)) by (apply revn_pos; [lia|exact P1]).
        assert (HL : N.log2 (revn 32 (s0 R_R1)) < 32).
        { apply N.log2_lt_pow2; [exact HR|]. apply revn_bound. exact P1. }
        assert (HS : N.size (revn 32 (s0 R_R1)) <= 32).
        { rewrite N.size_log2 by lia. lia. }
        eapply NIStep; [reflexivity|reflexivity|]; ISA_symbolic_interp.
        arm7_step. unfold ffsll_high_clz_post, ffsll_frame.
        elimstore. repeat split; try assumption. psimpl.
        rewrite msub_sub by exact HS. rewrite N.mod_small by lia. reflexivity.

      * unfold ffsll_high_clz_post, ffsll_frame in PRE.
        destruct PRE as (R1 & L0 & HNZ & MEM & SP & LR).
        arm7_step. unfold ffsll_join_post, ffsll_frame. repeat split; try assumption.
        left. repeat split; try assumption.

      * unfold ffsll_join_post, ffsll_frame in PRE.
        destruct PRE as ([JOIN|JOIN] & MEM & SP & LR).
        -- destruct JOIN as (R0 & L0 & HNZ).
           assert (HR : 0 < revn 32 (s0 R_R1)) by (apply revn_pos; [lia|exact P1]).
           assert (HL : N.log2 (revn 32 (s0 R_R1)) < 32).
           { apply N.log2_lt_pow2; [exact HR|]. apply revn_bound. exact P1. }
           assert (HS : N.size (revn 32 (s0 R_R1)) <= 32).
           { rewrite N.size_log2 by lia. lia. }
           assert (HS0 : 0 < N.size (revn 32 (s0 R_R1))).
           { rewrite N.size_log2 by lia. lia. }
           arm7_step. unfold ffsll_post, ffsll_result, ffsll_frame.
           assert (LZ : (s0 R_R0 =? 0) = true) by (apply N.eqb_eq; exact L0).
           assert (HZ : (s0 R_R1 =? 0) = false) by (apply N.eqb_neq; exact HNZ).
           rewrite LZ, HZ. elimstore. repeat split; try assumption. psimpl.
           pose proof (ffs_revn_size (s0 R_R1) ltac:(lia) P1) as HF. nia.
        -- destruct JOIN as (R0 & LNZ).
           assert (HR : 0 < revn 32 (s0 R_R0)) by (apply revn_pos; [lia|exact P0]).
           assert (HL : N.log2 (revn 32 (s0 R_R0)) < 32).
           { apply N.log2_lt_pow2; [exact HR|]. apply revn_bound. exact P0. }
           assert (HS : N.size (revn 32 (s0 R_R0)) <= 32).
           { rewrite N.size_log2 by lia. lia. }
           assert (HS0 : 0 < N.size (revn 32 (s0 R_R0))).
           { rewrite N.size_log2 by lia. lia. }
           arm7_step. unfold ffsll_post, ffsll_result, ffsll_frame.
           assert (HZ : (s0 R_R0 =? 0) = false) by (apply N.eqb_neq; exact LNZ).
           rewrite HZ. elimstore. repeat split; try assumption. psimpl.
           replace (1 + (32 - N.size (revn 32 (s0 R_R0))))
             with (33 - N.size (revn 32 (s0 R_R0))) by lia.
           exact (ffs_revn_size (s0 R_R0) ltac:(lia) P0).

      * unfold ffsll_low_post, ffsll_frame in PRE.
        destruct PRE as (R0 & R1 & LNZ & MEM & SP & LR).
        abstract (
          eapply NIStep; [reflexivity|reflexivity|]; ISA_symbolic_interp;
          arm7_step; unfold ffsll_low_rev_post, ffsll_frame;
          elimstore; repeat split; try assumption;
          change (rbit32e (s0 R_R0) = revn 32 (s0 R_R0)); apply rbit32e_eq).

      * unfold ffsll_low_rev_post, ffsll_frame in PRE.
        destruct PRE as (R0 & LNZ & MEM & SP & LR).
        assert (HR : 0 < revn 32 (s0 R_R0)) by (apply revn_pos; [lia|exact P0]).
        assert (HL : N.log2 (revn 32 (s0 R_R0)) < 32).
        { apply N.log2_lt_pow2; [exact HR|]. apply revn_bound. exact P0. }
        assert (HS : N.size (revn 32 (s0 R_R0)) <= 32).
        { rewrite N.size_log2 by lia. lia. }
        eapply NIStep; [reflexivity|reflexivity|]; ISA_symbolic_interp.
        arm7_step. unfold ffsll_low_clz_post, ffsll_frame.
        elimstore. repeat split; try assumption. psimpl.
        rewrite msub_sub by exact HS. rewrite N.mod_small by lia. reflexivity.

      * unfold ffsll_low_clz_post, ffsll_frame in PRE.
        destruct PRE as (R0 & LNZ & MEM & SP & LR).
        arm7_step. unfold ffsll_join_post, ffsll_frame. repeat split; try assumption.
        right. repeat split; assumption.

      * unfold ffsll_zero_post, ffsll_frame in PRE.
        destruct PRE as (R0 & L0 & H0 & MEM & SP & LR).
        arm7_step. unfold ffsll_post, ffsll_result, ffsll_frame.
        rewrite L0, H0. elimstore. repeat split; reflexivity.
Qed.
