(* iswdigit -- test for a wide decimal digit

   SEMANTICS
   ---------
   The implementation subtracts '0', compares the modular difference with 9,
   and uses a Thumb IT block to return one for an in-range digit and zero
   otherwise.

   SPECIFICATION (ISO C / POSIX iswdigit)
   --------------------------------------
   Input:   R0 = wc; start at lifted entry 0x4dad0.
   Output:  At BX LR at 0x4dada, R0 = 1 exactly when
            (wc - 0x30) mod 2^32 <= 9, and R0 = 0 otherwise.  Memory, SP, LR,
            and all AAPCS callee-saved registers are unchanged.

   PROVENANCE
   ----------
   Binary:  coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
            sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
   Lifter:  Ghidra 12.0 (headless) + pcode2coq, global addressing.
   Model:   This specification and proof were written by Kimi, an AI model by
            Moonshot AI, and machine-checked by Rocq.  Stopping before BX LR
            excludes the unmodeled ISA-mode-switch userop.
 *)

From Stdlib Require Import NArith.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_common armv7_tail iswdigit_armv7 iswdigit_l_armv7.
Import ARM7Notations.
Open Scope N.

Definition iswdigit_entry : addr := 0x4dad0.
Definition iswdigit_return : addr := 0x4dada.
Definition iswdigit_test (x : N) : bool := ((x ⊖ 0x30) <=? 0x9).

Definition iswdigit_frame (s0 s : store) : Prop :=
  s V_MEM32 = s0 V_MEM32 /\ s R_SP = s0 R_SP /\ s R_LR = s0 R_LR.

Definition iswdigit_sub_post (s0 s : store) : Prop :=
  s R_R0 = (s0 R_R0) ⊖ 0x30 /\ iswdigit_frame s0 s.

Definition iswdigit_cmp_post (s0 s : store) : Prop :=
  s R_R0 = (s0 R_R0) ⊖ 0x30 /\
  s R_CF = (if 0x9 <=? (s0 R_R0) ⊖ 0x30 then 1 else 0) /\
  s R_ZF = (if (s0 R_R0) ⊖ 0x30 =? 0x9 then 1 else 0) /\
  iswdigit_frame s0 s.

Definition iswdigit_mid (s0 s : store) : Prop :=
  s R_R0 = (if (s0 R_R0) ⊖ 0x30 <=? 0x9 then (s0 R_R0) ⊖ 0x30 else 0) /\
  s R_CF = (if 0x9 <=? (s0 R_R0) ⊖ 0x30 then 1 else 0) /\
  s R_ZF = (if (s0 R_R0) ⊖ 0x30 =? 0x9 then 1 else 0) /\
  iswdigit_frame s0 s.

Definition iswdigit_post (s0 s : store) : Prop :=
  s R_R0 = (if iswdigit_test (s0 R_R0) then 1 else 0) /\
  iswdigit_frame s0 s.

Definition iswdigit_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x4dad0 => Some (s = s0)
      | 0x4dad2 => Some (iswdigit_sub_post s0 s)
      | 0x4dad4 | 0x4dad6 => Some (iswdigit_cmp_post s0 s)
      | 0x4dad8 => Some (iswdigit_mid s0 s)
      | 0x4dada => Some (iswdigit_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition iswdigit_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => a =? iswdigit_return
  | _ => false
  end.

Theorem iswdigit_nwc : forall s1 s2, iswdigit_armv7 s1 = iswdigit_armv7 s2.
Proof. reflexivity. Qed.

Theorem iswdigit_welltyped : welltyped_prog arm7typctx iswdigit_armv7.
Proof. Picinae_typecheck. Qed.

Theorem iswdigit_preserves_memory :
  forall_endstates iswdigit_armv7 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem iswdigit_preserves_lr :
  forall_endstates iswdigit_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem iswdigit_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates iswdigit_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Theorem iswdigit_correct :
  forall prog (EXT : prog_subset iswdigit_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr iswdigit_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (iswdigit_invs s0) iswdigit_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL.
  eapply satisfies_all_pmono with (p1 := iswdigit_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold iswdigit_invs.
    repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [x1 s1] t1 START. rewrite ENTRY in START.
    clear - s0 MDL START.
    rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
    apply prove_invs.
    + simpl. rewrite ENTRY. arm7_step. reflexivity.
    + intros.
      erewrite startof_prefix in ENTRY; try eassumption.
      eapply models_at_invariant; try eassumption.
        apply iswdigit_welltyped.
      intro MDL1.
      clear - PRE MDL1.
      destruct_inv 32 PRE.

      * simpl in PRE. subst s0. arm7_step.
        unfold iswdigit_sub_post, iswdigit_frame.
        elimstore. repeat split; psimpl; reflexivity.

      * unfold iswdigit_sub_post, iswdigit_frame in PRE.
        destruct PRE as (R0 & MEM & SP & LR). arm7_step.
        unfold iswdigit_cmp_post, iswdigit_frame.
        elimstore. repeat split; psimpl; try assumption; try reflexivity.
        pose proof (msub_eqb_spec (s0 R_R0) 0x30 0x39) as H.
        specialize (H (ltac:(lia)) (ltac:(lia))).
        change (((s0 R_R0) ⊖ 0x30 =? 0x9) = (s0 R_R0 mod 2^32 =? 0x39)) in H.
        rewrite H, <- ?R0. reflexivity.

      * unfold iswdigit_cmp_post, iswdigit_frame in PRE.
        destruct PRE as (R0 & CF & ZF & MEM & SP & LR). arm7_step.
        unfold iswdigit_cmp_post, iswdigit_frame.
        elimstore. repeat split; assumption.

      * unfold iswdigit_cmp_post, iswdigit_frame in PRE.
        destruct PRE as (R0 & CF & ZF & MEM & SP & LR).
        solve_range_movhi ((s0 R_R0) ⊖ 0x30) 0x9 iswdigit_mid iswdigit_frame.

      * unfold iswdigit_mid, iswdigit_frame, iswdigit_test in PRE.
        destruct PRE as (R0 & CF & ZF & MEM & SP & LR).
        destruct (N.lt_trichotomy ((s0 R_R0) ⊖ 0x30) 0x9) as [LT|[EQ|GT]].
        -- assert (HLE : ((s0 R_R0) ⊖ 0x30 <=? 0x9) = true) by (apply N.leb_le; lia).
           assert (HCF : (0x9 <=? (s0 R_R0) ⊖ 0x30) = false) by (apply N.leb_gt; exact LT).
           assert (HZF : ((s0 R_R0) ⊖ 0x30 =? 0x9) = false) by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. rewrite HLE in R0. arm7_step.
           unfold iswdigit_post, iswdigit_test, iswdigit_frame. rewrite HLE.
           elimstore. repeat split; psimpl; try assumption; try reflexivity; try lia.
        -- assert (HLE : ((s0 R_R0) ⊖ 0x30 <=? 0x9) = true) by (apply N.leb_le; lia).
           assert (HCF : (0x9 <=? (s0 R_R0) ⊖ 0x30) = true) by (apply N.leb_le; lia).
           assert (HZF : ((s0 R_R0) ⊖ 0x30 =? 0x9) = true) by (apply N.eqb_eq; exact EQ).
           rewrite HCF, HZF in *. rewrite HLE in R0. arm7_step.
           unfold iswdigit_post, iswdigit_test, iswdigit_frame. rewrite HLE.
           elimstore. repeat split; psimpl; try assumption; try reflexivity; try lia.
        -- assert (HLE : ((s0 R_R0) ⊖ 0x30 <=? 0x9) = false) by (apply N.leb_gt; exact GT).
           assert (HCF : (0x9 <=? (s0 R_R0) ⊖ 0x30) = true) by (apply N.leb_le; lia).
           assert (HZF : ((s0 R_R0) ⊖ 0x30 =? 0x9) = false) by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. rewrite HLE in R0. arm7_step.
           unfold iswdigit_post, iswdigit_test, iswdigit_frame. rewrite HLE.
           elimstore. repeat split; psimpl; try assumption; try reflexivity; try lia.
Qed.


Definition iswdigit_l_entry : addr := 0x4dadc.

Theorem iswdigit_l_correct :
  forall prog (EXTW : prog_subset iswdigit_l_armv7 prog)
         (EXTB : prog_subset iswdigit_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr iswdigit_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (iswdigit_invs s0) iswdigit_exit (xs :: t).
Proof.
  intros. eapply tail_jmp_correct with (pjump := iswdigit_l_armv7)
    (entry := iswdigit_l_entry) (target := iswdigit_entry).
  - eassumption.
  - reflexivity.
  - intros [[] s] t'; reflexivity.
  - intros [[] s] t'; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - eassumption.
  - eassumption.
  - intros. eapply iswdigit_correct; eassumption.
Qed.
