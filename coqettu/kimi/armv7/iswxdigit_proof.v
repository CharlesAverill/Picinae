(* iswxdigit and iswxdigit_l -- wide hexadecimal-digit predicates

   SEMANTICS
   ---------
   An unsigned range test recognizes decimal digits and returns one early.
   Other inputs are case-folded with ORR #0x20 and tested for 'a' through 'f'.
   The _l entry is a direct tail branch and ignores its locale argument.

   SPECIFICATION (ISO C / POSIX iswxdigit)
   ---------------------------------------
   Input:   R0 = wc; start at lifted entry 0x4db96 (or 0x4dbb2 for _l).
   Output:  At either BX LR, R0 = 1 exactly when
            (wc - 0x30) mod 2^32 <= 9 or
            ((wc OR 0x20) - 0x61) mod 2^32 <= 5, and zero otherwise.
            Memory, SP, LR, and callee-saved registers are unchanged.

   PROVENANCE
   ----------
   Binary:  coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
            sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
   Lifter:  Ghidra 12.0 (headless) + pcode2coq, global addressing.
   Model:   This specification and proof were written by Kimi, an AI model by
            Moonshot AI, and machine-checked by Rocq.  The proofs stop before
            BX LR because the ISA-mode-switch userop is not modeled.
 *)

From Stdlib Require Import NArith.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_common armv7_tail iswxdigit_armv7 iswxdigit_l_armv7.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Definition iswxdigit_entry : addr := 0x4db96.
Definition iswxdigit_return : addr := 0x4dbac.
Definition iswxdigit_early_return : addr := 0x4dbb0.
Definition iswxdigit_l_entry : addr := 0x4dbb2.

Definition iswxdigit_digit (x : N) : bool := ((x ⊖ 0x30) <=? 0x9).
Definition iswxdigit_alpha (x : N) : bool := (((x .| 0x20) ⊖ 0x61) <=? 0x5).
Definition iswxdigit_test (x : N) : bool := iswxdigit_digit x || iswxdigit_alpha x.

Definition iswxdigit_frame (s0 s : store) : Prop :=
  s V_MEM32 = s0 V_MEM32 /\ s R_SP = s0 R_SP /\ s R_LR = s0 R_LR.

Definition iswxdigit_sub_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R3 = (s0 R_R0) ⊖ 0x30 /\ iswxdigit_frame s0 s.

Definition iswxdigit_cmp_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R3 = (s0 R_R0) ⊖ 0x30 /\
  s R_CF = (if 0x9 <=? (s0 R_R0) ⊖ 0x30 then 1 else 0) /\
  s R_ZF = (if (s0 R_R0) ⊖ 0x30 =? 0x9 then 1 else 0) /\
  iswxdigit_frame s0 s.

Definition iswxdigit_alpha_entry (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\
  iswxdigit_digit (s0 R_R0) = false /\ iswxdigit_frame s0 s.

Definition iswxdigit_orr_post (s0 s : store) : Prop :=
  s R_R0 = (s0 R_R0) .| 0x20 /\
  iswxdigit_digit (s0 R_R0) = false /\ iswxdigit_frame s0 s.

Definition iswxdigit_alpha_sub_post (s0 s : store) : Prop :=
  s R_R0 = ((s0 R_R0) .| 0x20) ⊖ 0x61 /\
  iswxdigit_digit (s0 R_R0) = false /\ iswxdigit_frame s0 s.

Definition iswxdigit_alpha_cmp_post (s0 s : store) : Prop :=
  s R_R0 = ((s0 R_R0) .| 0x20) ⊖ 0x61 /\
  s R_CF = (if 0x5 <=? ((s0 R_R0) .| 0x20) ⊖ 0x61 then 1 else 0) /\
  s R_ZF = (if ((s0 R_R0) .| 0x20) ⊖ 0x61 =? 0x5 then 1 else 0) /\
  iswxdigit_digit (s0 R_R0) = false /\ iswxdigit_frame s0 s.

Definition iswxdigit_mid (s0 s : store) : Prop :=
  s R_R0 = (if ((s0 R_R0) .| 0x20) ⊖ 0x61 <=? 0x5
            then ((s0 R_R0) .| 0x20) ⊖ 0x61 else 0) /\
  s R_CF = (if 0x5 <=? ((s0 R_R0) .| 0x20) ⊖ 0x61 then 1 else 0) /\
  s R_ZF = (if ((s0 R_R0) .| 0x20) ⊖ 0x61 =? 0x5 then 1 else 0) /\
  iswxdigit_digit (s0 R_R0) = false /\ iswxdigit_frame s0 s.

Definition iswxdigit_early (s0 s : store) : Prop :=
  iswxdigit_test (s0 R_R0) = true /\ iswxdigit_frame s0 s.

Definition iswxdigit_post (s0 s : store) : Prop :=
  s R_R0 = (if iswxdigit_test (s0 R_R0) then 1 else 0) /\
  iswxdigit_frame s0 s.

Definition iswxdigit_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x4db96 => Some (s = s0)
      | 0x4db9a => Some (iswxdigit_sub_post s0 s)
      | 0x4db9c => Some (iswxdigit_cmp_post s0 s)
      | 0x4db9e => Some (iswxdigit_alpha_entry s0 s)
      | 0x4dba2 => Some (iswxdigit_orr_post s0 s)
      | 0x4dba4 => Some (iswxdigit_alpha_sub_post s0 s)
      | 0x4dba6 | 0x4dba8 => Some (iswxdigit_alpha_cmp_post s0 s)
      | 0x4dbaa => Some (iswxdigit_mid s0 s)
      | 0x4dbae => Some (iswxdigit_early s0 s)
      | 0x4dbac | 0x4dbb0 => Some (iswxdigit_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition iswxdigit_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => (a =? iswxdigit_return) || (a =? iswxdigit_early_return)
  | _ => false
  end.

Theorem iswxdigit_nwc : forall s1 s2, iswxdigit_armv7 s1 = iswxdigit_armv7 s2.
Proof. reflexivity. Qed.

Theorem iswxdigit_welltyped : welltyped_prog arm7typctx iswxdigit_armv7.
Proof. Picinae_typecheck. Qed.

Theorem iswxdigit_preserves_memory :
  forall_endstates iswxdigit_armv7 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem iswxdigit_preserves_lr :
  forall_endstates iswxdigit_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem iswxdigit_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates iswxdigit_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Theorem iswxdigit_correct :
  forall prog (EXT : prog_subset iswxdigit_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr iswxdigit_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (iswxdigit_invs s0) iswxdigit_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL.
  eapply satisfies_all_pmono with (p1 := iswxdigit_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold iswxdigit_invs.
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
        apply iswxdigit_welltyped.
      intro MDL1.
      clear - PRE MDL1.
      destruct_inv 32 PRE.

      * simpl in PRE. subst s0. arm7_step.
        unfold iswxdigit_sub_post, iswxdigit_frame.
        elimstore. repeat split; psimpl; reflexivity.

      * unfold iswxdigit_sub_post, iswxdigit_frame in PRE.
        destruct PRE as (R0 & R3 & MEM & SP & LR). arm7_step.
        unfold iswxdigit_cmp_post, iswxdigit_frame.
        elimstore. repeat split; psimpl; try assumption; try reflexivity.
        pose proof (msub_eqb_spec (s0 R_R0) 0x30 0x39) as H.
        specialize (H (ltac:(lia)) (ltac:(lia))).
        change (((s0 R_R0) ⊖ 0x30 =? 0x9) = (s0 R_R0 mod 2^32 =? 0x39)) in H.
        rewrite H, <- ?R3. reflexivity.

      * unfold iswxdigit_cmp_post, iswxdigit_frame in PRE.
        destruct PRE as (R0 & R3 & CF & ZF & MEM & SP & LR).
        destruct (N.lt_trichotomy ((s0 R_R0) ⊖ 0x30) 0x9) as [LT|[EQ|GT]].
        -- assert (HLE : ((s0 R_R0) ⊖ 0x30 <=? 0x9) = true) by (apply N.leb_le; lia).
           assert (HCF : (0x9 <=? (s0 R_R0) ⊖ 0x30) = false) by (apply N.leb_gt; exact LT).
           assert (HZF : ((s0 R_R0) ⊖ 0x30 =? 0x9) = false) by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. arm7_step.
           unfold iswxdigit_early, iswxdigit_test, iswxdigit_digit, iswxdigit_frame.
           rewrite HLE. elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HLE : ((s0 R_R0) ⊖ 0x30 <=? 0x9) = true) by (apply N.leb_le; lia).
           assert (HCF : (0x9 <=? (s0 R_R0) ⊖ 0x30) = true) by (apply N.leb_le; lia).
           assert (HZF : ((s0 R_R0) ⊖ 0x30 =? 0x9) = true) by (apply N.eqb_eq; exact EQ).
           rewrite HCF, HZF in *. arm7_step.
           unfold iswxdigit_early, iswxdigit_test, iswxdigit_digit, iswxdigit_frame.
           rewrite HLE. elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HLE : ((s0 R_R0) ⊖ 0x30 <=? 0x9) = false) by (apply N.leb_gt; exact GT).
           assert (HCF : (0x9 <=? (s0 R_R0) ⊖ 0x30) = true) by (apply N.leb_le; lia).
           assert (HZF : ((s0 R_R0) ⊖ 0x30 =? 0x9) = false) by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. arm7_step.
           unfold iswxdigit_alpha_entry, iswxdigit_digit, iswxdigit_frame.
           rewrite HLE. elimstore. repeat split; psimpl; try assumption; reflexivity.

      * unfold iswxdigit_alpha_entry, iswxdigit_frame in PRE.
        destruct PRE as (R0 & HD & MEM & SP & LR). arm7_step.
        unfold iswxdigit_orr_post, iswxdigit_frame.
        elimstore. repeat split; psimpl; try assumption; reflexivity.

      * unfold iswxdigit_orr_post, iswxdigit_frame in PRE.
        destruct PRE as (R0 & HD & MEM & SP & LR). arm7_step.
        unfold iswxdigit_alpha_sub_post, iswxdigit_frame.
        elimstore. repeat split; psimpl; try assumption; try reflexivity;
          rewrite <- ?R0; reflexivity.

      * unfold iswxdigit_alpha_sub_post, iswxdigit_frame in PRE.
        destruct PRE as (R0 & HD & MEM & SP & LR). arm7_step.
        unfold iswxdigit_alpha_cmp_post, iswxdigit_frame.
        elimstore. repeat split; psimpl; try assumption; try reflexivity.
        pose proof (msub_eqb_spec ((s0 R_R0) .| 0x20) 0x61 0x66) as H.
        specialize (H (ltac:(lia)) (ltac:(lia))).
        change ((((s0 R_R0) .| 0x20) ⊖ 0x61 =? 0x5) =
                (((s0 R_R0) .| 0x20) mod 2^32 =? 0x66)) in H.
        rewrite H, <- ?R0. reflexivity.

      * unfold iswxdigit_alpha_cmp_post, iswxdigit_frame in PRE.
        destruct PRE as (R0 & CF & ZF & HD & MEM & SP & LR). arm7_step.
        unfold iswxdigit_alpha_cmp_post, iswxdigit_frame.
        elimstore. repeat split; assumption.

      * unfold iswxdigit_alpha_cmp_post, iswxdigit_frame in PRE.
        destruct PRE as (R0 & CF & ZF & HD & MEM & SP & LR).
        solve_range_movhi (((s0 R_R0) .| 0x20) ⊖ 0x61) 0x5 iswxdigit_mid iswxdigit_frame.

      * unfold iswxdigit_mid, iswxdigit_frame in PRE.
        destruct PRE as (R0 & CF & ZF & HD & MEM & SP & LR).
        destruct (N.lt_trichotomy (((s0 R_R0) .| 0x20) ⊖ 0x61) 0x5)
          as [LT|[EQ|GT]].
        -- assert (HLE : (((s0 R_R0) .| 0x20) ⊖ 0x61 <=? 0x5) = true)
             by (apply N.leb_le; lia).
           assert (HCF : (0x5 <=? ((s0 R_R0) .| 0x20) ⊖ 0x61) = false)
             by (apply N.leb_gt; exact LT).
           assert (HZF : (((s0 R_R0) .| 0x20) ⊖ 0x61 =? 0x5) = false)
             by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. rewrite HLE in R0. arm7_step.
           unfold iswxdigit_post, iswxdigit_test, iswxdigit_alpha, iswxdigit_frame.
           rewrite HD, HLE. elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HLE : (((s0 R_R0) .| 0x20) ⊖ 0x61 <=? 0x5) = true)
             by (apply N.leb_le; lia).
           assert (HCF : (0x5 <=? ((s0 R_R0) .| 0x20) ⊖ 0x61) = true)
             by (apply N.leb_le; lia).
           assert (HZF : (((s0 R_R0) .| 0x20) ⊖ 0x61 =? 0x5) = true)
             by (apply N.eqb_eq; exact EQ).
           rewrite HCF, HZF in *. rewrite HLE in R0. arm7_step.
           unfold iswxdigit_post, iswxdigit_test, iswxdigit_alpha, iswxdigit_frame.
           rewrite HD, HLE. elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HLE : (((s0 R_R0) .| 0x20) ⊖ 0x61 <=? 0x5) = false)
             by (apply N.leb_gt; exact GT).
           assert (HCF : (0x5 <=? ((s0 R_R0) .| 0x20) ⊖ 0x61) = true)
             by (apply N.leb_le; lia).
           assert (HZF : (((s0 R_R0) .| 0x20) ⊖ 0x61 =? 0x5) = false)
             by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. rewrite HLE in R0. arm7_step.
           unfold iswxdigit_post, iswxdigit_test, iswxdigit_alpha, iswxdigit_frame.
           rewrite HD, HLE. elimstore. repeat split; psimpl; try assumption; reflexivity.

      * unfold iswxdigit_early, iswxdigit_frame in PRE.
        destruct PRE as (HT & MEM & SP & LR). arm7_step.
        unfold iswxdigit_post, iswxdigit_frame. rewrite HT.
        elimstore. repeat split; psimpl; try assumption; reflexivity.
Qed.

Theorem iswxdigit_l_correct :
  forall prog (EXTW : prog_subset iswxdigit_l_armv7 prog)
         (EXTB : prog_subset iswxdigit_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr iswxdigit_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (iswxdigit_invs s0) iswxdigit_exit (xs :: t).
Proof.
  intros. eapply tail_jmp_correct with (pjump := iswxdigit_l_armv7)
    (entry := iswxdigit_l_entry) (target := iswxdigit_entry).
  - eassumption.
  - reflexivity.
  - intros [[] s] t'; reflexivity.
  - intros [[] s] t'; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - eassumption.
  - eassumption.
  - intros. eapply iswxdigit_correct; eassumption.
Qed.
