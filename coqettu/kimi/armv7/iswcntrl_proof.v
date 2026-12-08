(* iswcntrl and iswcntrl_l -- wide control-character predicates

   SEMANTICS
   ---------
   The implementation recognizes four modular 32-bit ranges: c <= 0x1f,
   c - 0x7f <= 0x20, c - 0x2028 <= 1, and c - 0xfff9 <= 2.  It uses two early
   BLS branches and a final Thumb IT block.  The _l entry tail-branches here and
   ignores its locale argument.

   SPECIFICATION (ISO C / POSIX iswcntrl)
   --------------------------------------
   Input:   R0 = wc; start at 0x4da48 (or 0x4da72 for _l), both lifted addresses.
   Output:  At either BX LR, R0 = 1 exactly when iswcntrl_test wc is true and
            zero otherwise.  Memory, SP, LR, and callee-saved registers are
            preserved.  The exact modular test also specifies out-of-range input.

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
  armv7_common armv7_tail iswcntrl_armv7 iswcntrl_l_armv7.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Definition iswcntrl_entry : addr := 0x4da48.
Definition iswcntrl_return : addr := 0x4da6c.
Definition iswcntrl_early_return : addr := 0x4da70.
Definition iswcntrl_l_entry : addr := 0x4da72.

Definition iswcntrl_ascii (c : N) : bool := (c <=? 0x1f).
Definition iswcntrl_del (c : N) : bool := ((c ⊖ 0x7f) <=? 0x20).
Definition iswcntrl_first (c : N) : bool := iswcntrl_ascii c || iswcntrl_del c.
Definition iswcntrl_second (c : N) : bool := ((c ⊖ 0x2028) <=? 1).
Definition iswcntrl_third (c : N) : bool := ((c ⊖ 0xfff9) <=? 2).
Definition iswcntrl_test (c : N) : bool :=
  iswcntrl_first c || iswcntrl_second c || iswcntrl_third c.

Definition iswcntrl_frame (s0 s : store) : Prop :=
  s V_MEM32 = s0 V_MEM32 /\ s R_SP = s0 R_SP /\ s R_LR = s0 R_LR.

Definition iswcntrl_sub1_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R3 = (s0 R_R0) ⊖ 0x7f /\ iswcntrl_frame s0 s.

Definition iswcntrl_cmp1_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R3 = (s0 R_R0) ⊖ 0x7f /\
  s R_CF = (if 0x1f <=? s0 R_R0 then 1 else 0) /\
  s R_ZF = (if s0 R_R0 =? 0x1f then 1 else 0) /\ iswcntrl_frame s0 s.

Definition iswcntrl_bls1_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\
  s R_CF = (if iswcntrl_ascii (s0 R_R0)
            then if 0x1f <=? s0 R_R0 then 1 else 0
            else if 0x20 <=? (s0 R_R0) ⊖ 0x7f then 1 else 0) /\
  s R_ZF = (if iswcntrl_ascii (s0 R_R0)
            then if s0 R_R0 =? 0x1f then 1 else 0
            else if (s0 R_R0) ⊖ 0x7f =? 0x20 then 1 else 0) /\
  iswcntrl_frame s0 s.

Definition iswcntrl_first_fail (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ iswcntrl_first (s0 R_R0) = false /\ iswcntrl_frame s0 s.

Definition iswcntrl_second_sub1 (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R3 = (s0 R_R0) ⊖ 0x2000 /\
  iswcntrl_first (s0 R_R0) = false /\ iswcntrl_frame s0 s.

Definition iswcntrl_second_sub2 (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R3 = (s0 R_R0) ⊖ 0x2028 /\
  iswcntrl_first (s0 R_R0) = false /\ iswcntrl_frame s0 s.

Definition iswcntrl_second_cmp (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R3 = (s0 R_R0) ⊖ 0x2028 /\
  s R_CF = (if 1 <=? (s0 R_R0) ⊖ 0x2028 then 1 else 0) /\
  s R_ZF = (if (s0 R_R0) ⊖ 0x2028 =? 1 then 1 else 0) /\
  iswcntrl_first (s0 R_R0) = false /\ iswcntrl_frame s0 s.

Definition iswcntrl_second_fail (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ iswcntrl_first (s0 R_R0) = false /\
  iswcntrl_second (s0 R_R0) = false /\ iswcntrl_frame s0 s.

Definition iswcntrl_third_sub1 (s0 s : store) : Prop :=
  s R_R0 = (s0 R_R0) ⊖ 0xff00 /\ iswcntrl_first (s0 R_R0) = false /\
  iswcntrl_second (s0 R_R0) = false /\ iswcntrl_frame s0 s.

Definition iswcntrl_third_sub2 (s0 s : store) : Prop :=
  s R_R0 = (s0 R_R0) ⊖ 0xfff9 /\ iswcntrl_first (s0 R_R0) = false /\
  iswcntrl_second (s0 R_R0) = false /\ iswcntrl_frame s0 s.

Definition iswcntrl_third_cmp (s0 s : store) : Prop :=
  s R_R0 = (s0 R_R0) ⊖ 0xfff9 /\
  s R_CF = (if 2 <=? (s0 R_R0) ⊖ 0xfff9 then 1 else 0) /\
  s R_ZF = (if (s0 R_R0) ⊖ 0xfff9 =? 2 then 1 else 0) /\
  iswcntrl_first (s0 R_R0) = false /\
  iswcntrl_second (s0 R_R0) = false /\ iswcntrl_frame s0 s.

Definition iswcntrl_mid (s0 s : store) : Prop :=
  s R_R0 = (if (s0 R_R0) ⊖ 0xfff9 <=? 2 then (s0 R_R0) ⊖ 0xfff9 else 0) /\
  s R_CF = (if 2 <=? (s0 R_R0) ⊖ 0xfff9 then 1 else 0) /\
  s R_ZF = (if (s0 R_R0) ⊖ 0xfff9 =? 2 then 1 else 0) /\
  iswcntrl_first (s0 R_R0) = false /\
  iswcntrl_second (s0 R_R0) = false /\ iswcntrl_frame s0 s.

Definition iswcntrl_early (s0 s : store) : Prop :=
  iswcntrl_test (s0 R_R0) = true /\ iswcntrl_frame s0 s.

Definition iswcntrl_post (s0 s : store) : Prop :=
  s R_R0 = (if iswcntrl_test (s0 R_R0) then 1 else 0) /\ iswcntrl_frame s0 s.

Definition iswcntrl_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x4da48 => Some (s = s0)
      | 0x4da4c => Some (iswcntrl_sub1_post s0 s)
      | 0x4da4e | 0x4da50 => Some (iswcntrl_cmp1_post s0 s)
      | 0x4da52 => Some (iswcntrl_bls1_post s0 s)
      | 0x4da54 => Some (iswcntrl_first_fail s0 s)
      | 0x4da58 => Some (iswcntrl_second_sub1 s0 s)
      | 0x4da5a => Some (iswcntrl_second_sub2 s0 s)
      | 0x4da5c => Some (iswcntrl_second_cmp s0 s)
      | 0x4da5e => Some (iswcntrl_second_fail s0 s)
      | 0x4da62 => Some (iswcntrl_third_sub1 s0 s)
      | 0x4da64 => Some (iswcntrl_third_sub2 s0 s)
      | 0x4da66 | 0x4da68 => Some (iswcntrl_third_cmp s0 s)
      | 0x4da6a => Some (iswcntrl_mid s0 s)
      | 0x4da6e => Some (iswcntrl_early s0 s)
      | 0x4da6c | 0x4da70 => Some (iswcntrl_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition iswcntrl_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => (a =? iswcntrl_return) || (a =? iswcntrl_early_return)
  | _ => false
  end.

Lemma iswcntrl_zf1 (c : N) : ((c ⊖ 0x7f) =? 0x20) = (c mod 2^32 =? 0x9f).
Proof. exact (msub_eqb_spec c 0x7f 0x9f (ltac:(lia)) (ltac:(lia))). Qed.

Lemma iswcntrl_zf2 (c : N) : ((c ⊖ 0x2028) =? 1) = (c mod 2^32 =? 0x2029).
Proof. exact (msub_eqb_spec c 0x2028 0x2029 (ltac:(lia)) (ltac:(lia))). Qed.

Lemma iswcntrl_zf3 (c : N) : ((c ⊖ 0xfff9) =? 2) = (c mod 2^32 =? 0xfffb).
Proof. exact (msub_eqb_spec c 0xfff9 0xfffb (ltac:(lia)) (ltac:(lia))). Qed.

Theorem iswcntrl_nwc : forall s1 s2, iswcntrl_armv7 s1 = iswcntrl_armv7 s2.
Proof. reflexivity. Qed.

Theorem iswcntrl_welltyped : welltyped_prog arm7typctx iswcntrl_armv7.
Proof. Picinae_typecheck. Qed.

Theorem iswcntrl_preserves_memory :
  forall_endstates iswcntrl_armv7 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem iswcntrl_preserves_lr :
  forall_endstates iswcntrl_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem iswcntrl_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates iswcntrl_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Theorem iswcntrl_correct :
  forall prog (EXT : prog_subset iswcntrl_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr iswcntrl_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (iswcntrl_invs s0) iswcntrl_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL.
  eapply satisfies_all_pmono with (p1 := iswcntrl_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold iswcntrl_invs.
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
        apply iswcntrl_welltyped.
      intro MDL1. clear - PRE MDL1.
      destruct_inv 32 PRE.

      * simpl in PRE. subst s0. arm7_step.
        unfold iswcntrl_sub1_post, iswcntrl_frame.
        elimstore. repeat split; psimpl; reflexivity.

      * unfold iswcntrl_sub1_post, iswcntrl_frame in PRE.
        destruct PRE as (R0 & R3 & MEM & SP & LR). arm7_step.
        unfold iswcntrl_cmp1_post, iswcntrl_frame.
        elimstore. repeat split; psimpl; try assumption; try reflexivity.
        rewrite N.mod_small by assumption. rewrite <- ?R0. reflexivity.

      * unfold iswcntrl_cmp1_post, iswcntrl_frame in PRE.
        destruct PRE as (R0 & R3 & CF & ZF & MEM & SP & LR). arm7_step.
        unfold iswcntrl_cmp1_post, iswcntrl_frame.
        elimstore. repeat split; assumption.

      * unfold iswcntrl_cmp1_post, iswcntrl_frame in PRE.
        destruct PRE as (R0 & R3 & CF & ZF & MEM & SP & LR).
        destruct (N.lt_trichotomy (s0 R_R0) 0x1f) as [LT|[EQ|GT]].
        -- assert (HA : iswcntrl_ascii (s0 R_R0) = true)
             by (unfold iswcntrl_ascii; apply N.leb_le; lia).
           assert (HCF : (0x1f <=? s0 R_R0) = false) by (apply N.leb_gt; exact LT).
           assert (HZF : (s0 R_R0 =? 0x1f) = false) by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. arm7_step.
           unfold iswcntrl_bls1_post, iswcntrl_frame. rewrite HA, HCF, HZF.
           elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HA : iswcntrl_ascii (s0 R_R0) = true)
             by (unfold iswcntrl_ascii; apply N.leb_le; lia).
           assert (HCF : (0x1f <=? s0 R_R0) = true) by (apply N.leb_le; lia).
           assert (HZF : (s0 R_R0 =? 0x1f) = true) by (apply N.eqb_eq; exact EQ).
           rewrite HCF, HZF in *. arm7_step.
           unfold iswcntrl_bls1_post, iswcntrl_frame. rewrite HA, HCF, HZF.
           elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HA : iswcntrl_ascii (s0 R_R0) = false)
             by (unfold iswcntrl_ascii; apply N.leb_gt; exact GT).
           assert (HCF : (0x1f <=? s0 R_R0) = true) by (apply N.leb_le; lia).
           assert (HZF : (s0 R_R0 =? 0x1f) = false) by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. arm7_step.
           unfold iswcntrl_bls1_post, iswcntrl_frame. rewrite HA.
           elimstore. repeat split; psimpl; try assumption; try reflexivity.
           rewrite <- ?R3, iswcntrl_zf1. reflexivity.

      * unfold iswcntrl_bls1_post, iswcntrl_frame in PRE.
        destruct PRE as (R0 & CF & ZF & MEM & SP & LR).
        destruct (iswcntrl_ascii (s0 R_R0)) eqn:HA; simpl in CF, ZF.
        -- apply N.leb_le in HA. destruct (N.lt_trichotomy (s0 R_R0) 0x1f) as [LT|[EQ|GT]]; [| |lia].
           ++ assert (HCF : (0x1f <=? s0 R_R0) = false) by (apply N.leb_gt; exact LT).
              assert (HZF : (s0 R_R0 =? 0x1f) = false) by (apply N.eqb_neq; lia).
              rewrite HCF, HZF in *. arm7_step.
              unfold iswcntrl_early, iswcntrl_test, iswcntrl_first, iswcntrl_ascii,
                iswcntrl_frame. rewrite (proj2 (N.leb_le _ _) (N.lt_le_incl _ _ LT)).
              elimstore. repeat split; psimpl; try assumption; reflexivity.
           ++ assert (HCF : (0x1f <=? s0 R_R0) = true) by (apply N.leb_le; lia).
              assert (HZF : (s0 R_R0 =? 0x1f) = true) by (apply N.eqb_eq; exact EQ).
              rewrite HCF, HZF in *. arm7_step.
              unfold iswcntrl_early, iswcntrl_test, iswcntrl_first, iswcntrl_ascii,
                iswcntrl_frame. rewrite EQ. simpl.
              elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HGT : 0x1f < s0 R_R0)
             by (unfold iswcntrl_ascii in HA; apply N.leb_gt; exact HA).
           destruct (iswcntrl_del (s0 R_R0)) eqn:HD.
           ++ unfold iswcntrl_del in HD. apply N.leb_le in HD.
              destruct (N.lt_trichotomy ((s0 R_R0) ⊖ 0x7f) 0x20) as [LT|[EQ|GT]]; [| |lia].
              ** assert (HCF : (0x20 <=? (s0 R_R0) ⊖ 0x7f) = false)
                   by (apply N.leb_gt; exact LT).
                 assert (HZF : ((s0 R_R0) ⊖ 0x7f =? 0x20) = false)
                   by (apply N.eqb_neq; lia).
                 rewrite HCF, HZF in *. arm7_step.
                 unfold iswcntrl_early, iswcntrl_test, iswcntrl_first,
                   iswcntrl_ascii, iswcntrl_del, iswcntrl_frame.
                 rewrite (proj2 (N.leb_gt _ _) HGT), (proj2 (N.leb_le _ _) HD).
                 elimstore. repeat split; psimpl; try assumption; reflexivity.
              ** assert (HCF : (0x20 <=? (s0 R_R0) ⊖ 0x7f) = true)
                   by (apply N.leb_le; lia).
                 assert (HZF : ((s0 R_R0) ⊖ 0x7f =? 0x20) = true)
                   by (apply N.eqb_eq; exact EQ).
                 rewrite HCF, HZF in *. arm7_step.
                 unfold iswcntrl_early, iswcntrl_test, iswcntrl_first,
                   iswcntrl_ascii, iswcntrl_del, iswcntrl_frame.
                 rewrite (proj2 (N.leb_gt _ _) HGT), EQ. simpl.
                 elimstore. repeat split; psimpl; try assumption; reflexivity.
           ++ assert (HCF : (0x20 <=? (s0 R_R0) ⊖ 0x7f) = true)
                by (apply N.leb_le; unfold iswcntrl_del in HD; apply N.leb_gt in HD; lia).
              assert (HZF : ((s0 R_R0) ⊖ 0x7f =? 0x20) = false)
                by (apply N.eqb_neq; unfold iswcntrl_del in HD; apply N.leb_gt in HD; lia).
              rewrite HCF, HZF in *. arm7_step.
              unfold iswcntrl_first_fail, iswcntrl_first, iswcntrl_frame.
              rewrite HA, HD. elimstore. repeat split; psimpl; try assumption; reflexivity.

      * unfold iswcntrl_first_fail, iswcntrl_frame in PRE.
        destruct PRE as (R0 & HF & MEM & SP & LR). arm7_step.
        unfold iswcntrl_second_sub1, iswcntrl_frame.
        elimstore. repeat split; psimpl; try assumption; reflexivity.

      * unfold iswcntrl_second_sub1, iswcntrl_frame in PRE.
        destruct PRE as (R0 & R3 & HF & MEM & SP & LR). arm7_step.
        unfold iswcntrl_second_sub2, iswcntrl_frame.
        elimstore. repeat split; psimpl; try assumption; try reflexivity.

      * unfold iswcntrl_second_sub2, iswcntrl_frame in PRE.
        destruct PRE as (R0 & R3 & HF & MEM & SP & LR). arm7_step.
        unfold iswcntrl_second_cmp, iswcntrl_frame.
        elimstore. repeat split; psimpl; try assumption; try reflexivity.
        rewrite <- ?R3, iswcntrl_zf2. reflexivity.

      * unfold iswcntrl_second_cmp, iswcntrl_frame in PRE.
        destruct PRE as (R0 & R3 & CF & ZF & HF & MEM & SP & LR).
        destruct (N.lt_trichotomy ((s0 R_R0) ⊖ 0x2028) 1) as [LT|[EQ|GT]].
        -- assert (HCF : (1 <=? (s0 R_R0) ⊖ 0x2028) = false) by (apply N.leb_gt; exact LT).
           assert (HZF : ((s0 R_R0) ⊖ 0x2028 =? 1) = false) by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. arm7_step.
           unfold iswcntrl_early, iswcntrl_test, iswcntrl_second, iswcntrl_frame.
           rewrite HF, (proj2 (N.leb_le _ _) (N.lt_le_incl _ _ LT)).
           elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HCF : (1 <=? (s0 R_R0) ⊖ 0x2028) = true) by (apply N.leb_le; lia).
           assert (HZF : ((s0 R_R0) ⊖ 0x2028 =? 1) = true) by (apply N.eqb_eq; exact EQ).
           rewrite HCF, HZF in *. arm7_step.
           unfold iswcntrl_early, iswcntrl_test, iswcntrl_second, iswcntrl_frame.
           rewrite HF, EQ. simpl.
           elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HCF : (1 <=? (s0 R_R0) ⊖ 0x2028) = true) by (apply N.leb_le; lia).
           assert (HZF : ((s0 R_R0) ⊖ 0x2028 =? 1) = false) by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. arm7_step.
           unfold iswcntrl_second_fail, iswcntrl_second, iswcntrl_frame.
           rewrite HF, (proj2 (N.leb_gt _ _) GT).
           elimstore. repeat split; psimpl; try assumption; reflexivity.

      * unfold iswcntrl_second_fail, iswcntrl_frame in PRE.
        destruct PRE as (R0 & HF & HS & MEM & SP & LR). arm7_step.
        unfold iswcntrl_third_sub1, iswcntrl_frame.
        elimstore. repeat split; psimpl; try assumption; reflexivity.

      * unfold iswcntrl_third_sub1, iswcntrl_frame in PRE.
        destruct PRE as (R0 & HF & HS & MEM & SP & LR). arm7_step.
        unfold iswcntrl_third_sub2, iswcntrl_frame.
        elimstore. repeat split; psimpl; try assumption; try reflexivity.

      * unfold iswcntrl_third_sub2, iswcntrl_frame in PRE.
        destruct PRE as (R0 & HF & HS & MEM & SP & LR). arm7_step.
        unfold iswcntrl_third_cmp, iswcntrl_frame.
        elimstore. repeat split; psimpl; try assumption; try reflexivity.
        rewrite <- ?R0, iswcntrl_zf3. reflexivity.

      * unfold iswcntrl_third_cmp, iswcntrl_frame in PRE.
        destruct PRE as (R0 & CF & ZF & HF & HS & MEM & SP & LR). arm7_step.
        unfold iswcntrl_third_cmp, iswcntrl_frame.
        elimstore. repeat split; assumption.

      * unfold iswcntrl_third_cmp, iswcntrl_frame in PRE.
        destruct PRE as (R0 & CF & ZF & HF & HS & MEM & SP & LR).
        solve_range_movhi ((s0 R_R0) ⊖ 0xfff9) 2 iswcntrl_mid iswcntrl_frame.

      * unfold iswcntrl_mid, iswcntrl_frame in PRE.
        destruct PRE as (R0 & CF & ZF & HF & HS & MEM & SP & LR).
        destruct (N.lt_trichotomy ((s0 R_R0) ⊖ 0xfff9) 2) as [LT|[EQ|GT]].
        -- assert (HLE : ((s0 R_R0) ⊖ 0xfff9 <=? 2) = true) by (apply N.leb_le; lia).
           assert (HCF : (2 <=? (s0 R_R0) ⊖ 0xfff9) = false) by (apply N.leb_gt; exact LT).
           assert (HZF : ((s0 R_R0) ⊖ 0xfff9 =? 2) = false) by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. rewrite HLE in R0. arm7_step.
           unfold iswcntrl_post, iswcntrl_test, iswcntrl_third, iswcntrl_frame.
           rewrite HF, HS, HLE. elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HLE : ((s0 R_R0) ⊖ 0xfff9 <=? 2) = true) by (apply N.leb_le; lia).
           assert (HCF : (2 <=? (s0 R_R0) ⊖ 0xfff9) = true) by (apply N.leb_le; lia).
           assert (HZF : ((s0 R_R0) ⊖ 0xfff9 =? 2) = true) by (apply N.eqb_eq; exact EQ).
           rewrite HCF, HZF in *. rewrite HLE in R0. arm7_step.
           unfold iswcntrl_post, iswcntrl_test, iswcntrl_third, iswcntrl_frame.
           rewrite HF, HS, HLE. elimstore. repeat split; psimpl; try assumption; reflexivity.
        -- assert (HLE : ((s0 R_R0) ⊖ 0xfff9 <=? 2) = false) by (apply N.leb_gt; exact GT).
           assert (HCF : (2 <=? (s0 R_R0) ⊖ 0xfff9) = true) by (apply N.leb_le; lia).
           assert (HZF : ((s0 R_R0) ⊖ 0xfff9 =? 2) = false) by (apply N.eqb_neq; lia).
           rewrite HCF, HZF in *. rewrite HLE in R0. arm7_step.
           unfold iswcntrl_post, iswcntrl_test, iswcntrl_third, iswcntrl_frame.
           rewrite HF, HS, HLE. elimstore. repeat split; psimpl; try assumption; reflexivity.

      * unfold iswcntrl_early, iswcntrl_frame in PRE.
        destruct PRE as (HT & MEM & SP & LR). arm7_step.
        unfold iswcntrl_post, iswcntrl_frame. rewrite HT.
        elimstore. repeat split; psimpl; try assumption; reflexivity.
Qed.

Theorem iswcntrl_l_correct :
  forall prog (EXTW : prog_subset iswcntrl_l_armv7 prog)
         (EXTB : prog_subset iswcntrl_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr iswcntrl_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (iswcntrl_invs s0) iswcntrl_exit (xs :: t).
Proof.
  intros. eapply tail_jmp_correct with (pjump := iswcntrl_l_armv7)
    (entry := iswcntrl_l_entry) (target := iswcntrl_entry).
  - eassumption.
  - reflexivity.
  - intros [[] s] t'; reflexivity.
  - intros [[] s] t'; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - eassumption.
  - eassumption.
  - intros. eapply iswcntrl_correct; eassumption.
Qed.
