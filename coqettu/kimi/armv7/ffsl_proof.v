(* ffsl -- find the least significant set bit in a 32-bit long

   Input: R0 is a 32-bit unsigned word.  Output at BX LR: R0 is zero for
   input zero, and otherwise one plus the index of the least significant
   set bit.  Memory, SP, LR, and callee-saved registers are preserved.

   Binary: coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
   sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
   ffsl at lifted entry 0x5082e.  Ghidra 12.0 + pcode2coq.
   Specification and proof by Kimi, machine-checked by Rocq.  The proof stops
   before BX LR because its ISA-mode-switch userop is unmodeled.
 *)

From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_common armv7_bitrev ffsl_armv7.
Import ARM7Notations.
Open Scope N.

Definition ffsl_entry : addr := 0x5082e.
Definition ffsl_return : addr := 0x5083a.

Definition ffsl_result (x : N) : N :=
  if x =? 0 then 0 else N.size (lowbit32 x).

Definition ffsl_frame (s0 s : store) : Prop :=
  s V_MEM32 = s0 V_MEM32 /\ s R_SP = s0 R_SP /\ s R_LR = s0 R_LR.

Definition ffsl_rev_post (s0 s : store) : Prop :=
  s R_R0 = revn 32 (s0 R_R0) /\ s0 R_R0 <> 0 /\ ffsl_frame s0 s.

Definition ffsl_clz_post (s0 s : store) : Prop :=
  s R_R0 = 32 - N.size (revn 32 (s0 R_R0)) /\
  s0 R_R0 <> 0 /\ ffsl_frame s0 s.

Definition ffsl_post (s0 s : store) : Prop :=
  s R_R0 = ffsl_result (s0 R_R0) /\ ffsl_frame s0 s.

Definition ffsl_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x5082e => Some (s = s0)
      | 0x50830 => Some (s = s0 /\ s0 R_R0 <> 0)
      | 0x50834 => Some (ffsl_rev_post s0 s)
      | 0x50838 => Some (ffsl_clz_post s0 s)
      | 0x5083a => Some (ffsl_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition ffsl_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => a =? ffsl_return
  | _ => false
  end.

Theorem ffsl_nwc : forall s1 s2, ffsl_armv7 s1 = ffsl_armv7 s2.
Proof. reflexivity. Qed.

Theorem ffsl_welltyped : welltyped_prog arm7typctx ffsl_armv7.
Proof. exact welltyped. Qed.

Theorem ffsl_preserves_memory :
  forall_endstates ffsl_armv7 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ffsl_preserves_lr :
  forall_endstates ffsl_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ffsl_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates ffsl_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Theorem ffsl_correct :
  forall prog (EXT : prog_subset ffsl_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr ffsl_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (ffsl_invs s0) ffsl_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL.
  pose proof (models_var R_R0 MDL) as P0.
  eapply satisfies_all_pmono with (p1 := ffsl_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold ffsl_invs.
    repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [x1 s1] t1 START. rewrite ENTRY in START.
    clear - s0 MDL P0 START.
    rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
    apply prove_invs.
    + simpl. rewrite ENTRY. arm7_step. reflexivity.
    + intros.
      erewrite startof_prefix in ENTRY; try eassumption.
      eapply models_at_invariant; try eassumption.
        apply ffsl_welltyped.
      intro MDL1.
      clear - PRE MDL1 P0.
      destruct_inv 32 PRE.

      * simpl in PRE. subst s0. arm7_step.
        -- unfold ffsl_post, ffsl_result, ffsl_frame.
           elimstore. rewrite BC.
           assert (HZ : vR_R0 = 0) by (apply N.eqb_eq; exact BC).
           rewrite HZ. repeat split; reflexivity.
        -- repeat split; try reflexivity. apply N.eqb_neq. exact BC.

      * destruct PRE as (SS & NZ).
        abstract (
          subst s0; arm7_step;
          unfold ffsl_rev_post, ffsl_frame; elimstore; repeat split; try assumption;
          assert (HT : N.shiftr vR_R0 31 < 2)
            by (rewrite N.shiftr_div_pow2;
                apply N.div_lt_upper_bound; [discriminate|];
                change (2*2^31) with (2^32); exact P0);
          replace (N.shiftr vR_R0 31) with (N.shiftr vR_R0 31 mod 2)
            by (apply N.mod_small; exact HT);
          change (rbit32e vR_R0 = revn 32 vR_R0); apply rbit32e_eq).

      * unfold ffsl_rev_post, ffsl_frame in PRE.
        destruct PRE as (R0 & NZ & MEM & SP & LR).
        assert (HR : 0 < revn 32 (s0 R_R0)) by (apply revn_pos; [lia|exact P0]).
        assert (HL : N.log2 (revn 32 (s0 R_R0)) < 32).
        { apply N.log2_lt_pow2; [exact HR|]. apply revn_bound. exact P0. }
        assert (HS : N.size (revn 32 (s0 R_R0)) <= 32).
        { rewrite N.size_log2 by lia. lia. }
        eapply NIStep; [reflexivity|reflexivity|]; ISA_symbolic_interp.
        arm7_step. unfold ffsl_clz_post, ffsl_frame.
        elimstore. repeat split; try assumption. psimpl.
        rewrite msub_sub by exact HS. rewrite N.mod_small by lia. reflexivity.

      * unfold ffsl_clz_post, ffsl_frame in PRE.
        destruct PRE as (R0 & NZ & MEM & SP & LR).
        assert (HR : 0 < revn 32 (s0 R_R0)) by (apply revn_pos; [lia|exact P0]).
        assert (HL : N.log2 (revn 32 (s0 R_R0)) < 32).
        { apply N.log2_lt_pow2; [exact HR|]. apply revn_bound. exact P0. }
        assert (HS : N.size (revn 32 (s0 R_R0)) <= 32).
        { rewrite N.size_log2 by lia. lia. }
        assert (HS0 : 0 < N.size (revn 32 (s0 R_R0))).
        { rewrite N.size_log2 by lia. lia. }
        arm7_step. unfold ffsl_post, ffsl_result, ffsl_frame.
        assert (HZ : (s0 R_R0 =? 0) = false) by (apply N.eqb_neq; exact NZ).
        rewrite HZ. elimstore. repeat split; try assumption. psimpl.
        replace (1 + (32 - N.size (revn 32 (s0 R_R0))))
          with (33 - N.size (revn 32 (s0 R_R0))) by lia.
        exact (ffs_revn_size (s0 R_R0) ltac:(lia) P0).
Qed.
