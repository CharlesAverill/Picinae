(* wmemcmp -- compare two bounded arrays of 32-bit words

   Input: R0 = a, R1 = b, R2 = n.  The result is zero if all n words match;
   otherwise it is 0xffffffff when the first differing word of a is unsigned
   smaller than b's, and 1 when it is larger.  Memory, SP, LR, and callee-saved
   registers are preserved.

   Binary: coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
   sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
   wmemcmp at lifted entry 0x5c460.  Ghidra 12.0 + pcode2coq.
   Specification and proof by Kimi, machine-checked by Rocq.  The proof stops
   before BX LR because its ISA-mode-switch userop is unmodeled.
 *)

From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_common armv7_wide wmemcmp_armv7.
Import ARM7Notations.
Open Scope N.

Definition wmemcmp_entry : addr := 0x5c460.

Definition wequal (m : memory) (a b k : N) : Prop :=
  forall i, i < k -> m Ⓓ[waddr a i] = m Ⓓ[waddr b i].

Lemma wequal_succ (m : memory) (a b k : N) :
  wequal m a b k -> m Ⓓ[waddr a k] = m Ⓓ[waddr b k] -> wequal m a b (k+1).
Proof.
  intros HP HE i HI. destruct (N.eq_dec i k) as [E|E].
  - subst i. exact HE.
  - apply HP. lia.
Qed.

Definition wcmp (a b : N) : N :=
  if a <? b then 0xffffffff else if b <? a then 1 else 0.

Definition wmemcmp_frame (s0 s : store) : Prop :=
  s0 R_R2 < 2^32 /\ s V_MEM32 = s0 V_MEM32 /\
  s R_SP = s0 R_SP /\ s R_LR = s0 R_LR.

Definition wmemcmp_scan (s0 s : store) : Prop :=
  exists k, k <= s0 R_R2 /\
    s R_R0 = waddr (s0 R_R0) k /\ s R_R1 = waddr (s0 R_R1) k /\
    s R_R2 = (s0 R_R2) ⊖ k /\
    wequal (s0 V_MEM32) (s0 R_R0) (s0 R_R1) k /\ wmemcmp_frame s0 s.

Definition wmemcmp_probe (s0 s : store) : Prop :=
  exists k, k < s0 R_R2 /\
    s R_R0 = waddr (s0 R_R0) k /\ s R_R1 = waddr (s0 R_R1) k /\
    s R_R2 = (s0 R_R2) ⊖ k /\
    wequal (s0 V_MEM32) (s0 R_R0) (s0 R_R1) k /\ wmemcmp_frame s0 s.

Definition wmemcmp_diff (s0 s : store) : Prop :=
  exists k, k < s0 R_R2 /\
    s R_R12 = s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k] /\
    s R_R3 = s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k] /\
    s R_CF = (if s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k] <=?
                 s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k] then 1 else 0) /\
    s R_ZF = 0 /\
    s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k] <>
      s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k] /\
    wequal (s0 V_MEM32) (s0 R_R0) (s0 R_R1) k /\ wmemcmp_frame s0 s.

Definition wmemcmp_post (s0 s : store) : Prop :=
  exists k, k <= s0 R_R2 /\
    wequal (s0 V_MEM32) (s0 R_R0) (s0 R_R1) k /\
    ((k = s0 R_R2 /\ s R_R0 = 0) \/
     (k < s0 R_R2 /\ s R_R0 = wcmp
       (s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k])
       (s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k]))) /\
    wmemcmp_frame s0 s.

Definition wmemcmp_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x5c460 => Some (wmemcmp_scan s0 s)
      | 0x5c462 => Some (wmemcmp_probe s0 s)
      | 0x5c476 => Some (wmemcmp_diff s0 s)
      | 0x5c47e | 0x5c482 | 0x5c488 => Some (wmemcmp_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition wmemcmp_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ =>
      (a =? 0x5c47e) || (a =? 0x5c482) || (a =? 0x5c488)
  | _ => false
  end.

Theorem wmemcmp_nwc : forall s1 s2, wmemcmp_armv7 s1 = wmemcmp_armv7 s2.
Proof. reflexivity. Qed.

Theorem wmemcmp_welltyped : welltyped_prog arm7typctx wmemcmp_armv7.
Proof. exact welltyped. Qed.

Theorem wmemcmp_preserves_memory :
  forall_endstates wmemcmp_armv7 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem wmemcmp_preserves_lr :
  forall_endstates wmemcmp_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem wmemcmp_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates wmemcmp_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Theorem wmemcmp_correct :
  forall prog (EXT : prog_subset wmemcmp_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr wmemcmp_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (wmemcmp_invs s0) wmemcmp_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL.
  pose proof (models_var R_R2 MDL) as P2.
  eapply satisfies_all_pmono with (p1 := wmemcmp_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold wmemcmp_invs.
    repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [x1 s1] t1 START. rewrite ENTRY in START.
    clear - s0 MDL P2 START.
    rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
    apply prove_invs.
    + simpl. rewrite ENTRY. arm7_step.
      unfold wmemcmp_scan, wmemcmp_frame, waddr. exists 0.
      repeat split; psimpl; try reflexivity; try lia.
      intros i HI. lia.
    + intros.
      erewrite startof_prefix in ENTRY; try eassumption.
      eapply models_at_invariant; try eassumption.
        apply wmemcmp_welltyped.
      intro MDL1.
      clear - PRE MDL1 P2.
      destruct_inv 32 PRE.

      * unfold wmemcmp_scan, wmemcmp_frame in PRE.
        destruct PRE as (k & KN & R0 & R1 & R2 & PREFIX & NB & MEM & SP & LR).
        arm7_step.
        -- apply N.eqb_eq in BC. rewrite !N.mod_small in BC by lia.
           assert (k = s0 R_R2) by lia. subst k. arm7_step.
           unfold wmemcmp_post, wmemcmp_frame. exists (s0 R_R2).
           repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
        -- apply N.eqb_neq in BC. rewrite !N.mod_small in BC by lia.
           assert (HK : k < s0 R_R2) by lia.
           unfold wmemcmp_probe, wmemcmp_frame. exists k.
           repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.

      * unfold wmemcmp_probe, wmemcmp_frame in PRE.
        destruct PRE as (k & HK & R0 & R1 & R2 & PREFIX & NB & MEM & SP & LR).
        do 6 arm7_step. arm7_step.
        -- destruct (s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k] =?
                    s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k]) eqn:EQ;
             cbn in BC; try discriminate.
           apply N.eqb_eq in EQ. unfold wmemcmp_scan, wmemcmp_frame.
           exists (k+1). repeat split; elimstore; psimpl; try assumption; try reflexivity.
           all: try (unfold waddr; psimpl; nia).
           all: try (rewrite (msub_sub 32 (s0 R_R2) k) by lia;
                     rewrite (msub_sub 32 (s0 R_R2) (k+1)) by lia;
                     rewrite !N.mod_small by lia; lia).
           replace (1+k) with (k+1) by lia. apply wequal_succ; assumption.
        -- destruct (s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k] =?
                    s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k]) eqn:EQ;
             cbn in BC; try discriminate.
           apply N.eqb_neq in EQ. unfold wmemcmp_diff, wmemcmp_frame.
           exists k. repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.

      * unfold wmemcmp_diff, wmemcmp_frame in PRE.
        destruct PRE as (k & HK & R12 & R3 & CF & ZF & NE & PREFIX & NB & MEM & SP & LR).
        arm7_step.
        -- do 3 arm7_step. unfold wmemcmp_post, wmemcmp_frame, wcmp. exists k.
           repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
           right. repeat split; try assumption.
           psimpl in BC. simpl in BC.
           destruct (s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k] <=?
                     s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k]) eqn:HLE; simpl in BC; try discriminate.
           apply N.leb_le in HLE.
           assert (HGT : s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k] <
                         s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k]) by lia.
           assert (HLT : (s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k] <?
                          s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k]) = false)
             by (apply N.ltb_ge; lia).
           assert (HGTB : (s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k] <?
                           s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k]) = true)
             by (apply N.ltb_lt; exact HGT).
           rewrite HLT, HGTB. reflexivity.
        -- arm7_step. unfold wmemcmp_post, wmemcmp_frame, wcmp. exists k.
           repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
           right. repeat split; try assumption.
           psimpl in BC. simpl in BC.
           destruct (s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k] <=?
                     s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k]) eqn:HLE; simpl in BC; try discriminate.
           assert (HLT : (s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k] <?
                          s0 V_MEM32 Ⓓ[waddr (s0 R_R1) k]) = true)
             by (apply N.ltb_lt, N.leb_gt; exact HLE).
           rewrite HLT. reflexivity.
Qed.
