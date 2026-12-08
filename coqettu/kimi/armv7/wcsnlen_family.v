From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_prog_subset armv7_wide wmemchr_armv7 wmemchr_proof wcsnlen_armv7.
Import ARM7Notations.
Open Scope N.

Definition wcsnlen_program : program := updateall2 wcsnlen_armv7 wmemchr_armv7.

Lemma wcsnlen_program_contains_wcsnlen : prog_subset wcsnlen_armv7 wcsnlen_program.
Proof.
  intros s a insn H. unfold wcsnlen_program, updateall2, updateall, wmemchr_armv7.
  repeat first
    [ exact H | discriminate H
    | match goal with |- context [match ?n with _ => _ end] => is_var n; destruct n end ].
Qed.

Lemma wcsnlen_program_contains_wmemchr : prog_subset wmemchr_armv7 wcsnlen_program.
Proof. apply prog_subset_updateall2. Qed.

Theorem wcsnlen_program_welltyped : welltyped_prog arm7typctx wcsnlen_program.
Proof.
  intros s a. unfold wcsnlen_program, updateall2, updateall.
  destruct (wmemchr_armv7 s a) as [[sz q]|] eqn:H.
  - pose proof (wmemchr_armv7.welltyped s a) as WT. rewrite H in WT. exact WT.
  - apply wcsnlen_armv7.welltyped.
Qed.

Definition wcsnlen_mem (s0 : store) : memory :=
  setmem 32 LittleE 4
    (setmem 32 LittleE 4
      (setmem 32 LittleE 4 (s0 V_MEM32) ((s0 R_SP) ⊖ 4) (s0 R_LR))
      ((s0 R_SP) ⊖ 8) (s0 R_R4))
    ((s0 R_SP) ⊖ 12) (s0 R_R1).

Definition wcsnlen_precall (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\ s R_R1 = 0 /\ s R_R2 = s0 R_R1 /\
  s R_R4 = s0 R_R0 /\ s R_SP = (s0 R_SP) ⊖ 16 /\
  s V_MEM32 = wcsnlen_mem s0 /\ s R_LR = 0x5c1cf.

Definition wcsnlen_after_call (ps s : store) : Prop :=
  exists k, k <= ps R_R1 /\
    wprefix (wcsnlen_mem ps) (ps R_R0) 0 k /\
    ((k = ps R_R1 /\ s R_R0 = 0) \/
     (k < ps R_R1 /\ s R_R0 = waddr (ps R_R0) k /\
      wcsnlen_mem ps Ⓓ[waddr (ps R_R0) k] = 0)) /\
    s V_MEM32 = wcsnlen_mem ps /\ s R_SP = (ps R_SP) ⊖ 16 /\
    s R_R4 = ps R_R0.

Definition wcsnlen_post (s0 s : store) : Prop :=
  exists k, k <= s0 R_R1 /\
    wprefix (wcsnlen_mem s0) (s0 R_R0) 0 k /\
    ((k = s0 R_R1 /\ s R_R0 = s0 R_R1) \/
     (k < s0 R_R1 /\ s R_R0 = k /\
      wcsnlen_mem s0 Ⓓ[waddr (s0 R_R0) k] = 0)) /\
    s V_MEM32 = wcsnlen_mem s0 /\ s R_SP = (s0 R_SP) ⊖ 8 /\
    s R_R4 = s0 R_R0.

Definition wcsnlen_family (cs ps : store) : invariant_set :=
  fun T Inv Post NoInv s a =>
  match a with
  | 0x5c444 => Inv 0 (s = cs)
  | 0x5c448 => Inv 0 (wmemchr_scan cs s)
  | 0x5c44a => Inv 0 (wmemchr_probe cs s)
  | 0x5c45a | 0x5c45e => Post 0 (wmemchr_post cs s)
  | 0x5c1be => Inv 1 (s = ps)
  | 0x5c1ce => Inv 1 (wcsnlen_after_call ps s)
  | 0x5c1d6 => Post 1 (wcsnlen_post ps s)
  | _ => NoInv
  end.

Theorem wmemchr_family_correct :
  forall cs ps t xs (ENTRY : startof t xs = (Addr 0x5c444, cs))
         (MDL : models arm7typctx cs),
    satisfies_all wcsnlen_program
      (make_invs 0 wcsnlen_program (wcsnlen_family cs ps))
      (make_exits 0 wcsnlen_program (wcsnlen_family cs ps)) (xs :: t).
Proof.
  intros cs ps t xs ENTRY MDL.
  pose proof (models_var R_R1 MDL) as P1.
  pose proof (models_var R_R2 MDL) as P2.
  apply prove_invs.
  - simpl. rewrite ENTRY. arm7_step. reflexivity.
  - intros.
    erewrite startof_prefix in ENTRY; try eassumption.
    eapply models_at_invariant; try eassumption.
      apply wcsnlen_program_welltyped.
    intro MDL1.
    clear - PRE MDL1 P1 P2.
    destruct_inv 32 PRE.

    * simpl in PRE. subst cs. do 2 arm7_step.
      unfold wmemchr_scan, wmemchr_frame, waddr. exists 0.
      repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
      intros i HI. lia.

    * unfold wmemchr_scan, wmemchr_frame in PRE.
      destruct PRE as (k & KN & R3 & R2 & R12 & PREFIX & NB & MEM & SP & LR & R4C).
      arm7_step.
      -- apply N.eqb_eq in BC.
         rewrite !N.mod_small in BC by lia.
         assert (k = cs R_R2) by lia. subst k. arm7_step.
         unfold wmemchr_post, wmemchr_frame. exists (cs R_R2).
         repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
      -- apply N.eqb_neq in BC.
         rewrite !N.mod_small in BC by lia.
         assert (HK : k < cs R_R2) by lia.
         unfold wmemchr_probe, wmemchr_frame. exists k.
         repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.

    * unfold wmemchr_probe, wmemchr_frame in PRE.
      destruct PRE as (k & HK & R3 & R2 & R12 & PREFIX & NB & MEM & SP & LR & R4C).
      do 5 arm7_step. arm7_step.
      -- apply N.eqb_eq in BC. unfold wmemchr_post, wmemchr_frame.
         exists k. repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
      -- apply N.eqb_neq in BC. unfold wmemchr_scan, wmemchr_frame.
         exists (k+1). repeat split; elimstore; psimpl; try assumption; try reflexivity.
         all: try (unfold waddr; psimpl; clear - HK; nia).
         all: try (rewrite (msub_sub 32 (cs R_R2) k) by lia;
                   rewrite (msub_sub 32 (cs R_R2) (k+1)) by lia;
                   rewrite !N.mod_small by lia; lia).
         replace (1+k) with (k+1) by lia.
         apply wprefix_succ; [exact PREFIX|].
         psimpl in BC.
         rewrite N.mod_small in BC by exact P1. exact BC.
Qed.
