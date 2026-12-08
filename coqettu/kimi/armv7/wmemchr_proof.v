(* wmemchr -- bounded search for a 32-bit wide character

   Input: R0 = s, R1 = c, R2 = n.  The result is the address of the first
   matching word among s[0..n), or zero if there is no match.  The postcondition
   uses an existential first-hit index k and a prefix of unequal words.
   Memory, SP, LR, and callee-saved registers are preserved.

   Binary: coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
   sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
   wmemchr at lifted entry 0x5c444.  Ghidra 12.0 + pcode2coq.
   Specification and proof by Kimi, machine-checked by Rocq.  The proof stops
   before BX LR because its ISA-mode-switch userop is unmodeled.
 *)

From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_common armv7_wide wmemchr_armv7.
Import ARM7Notations.
Open Scope N.

Definition wmemchr_entry : addr := 0x5c444.

Definition wmemchr_frame (s0 s : store) : Prop :=
  s0 R_R2 < 2^32 /\ s V_MEM32 = s0 V_MEM32 /\
  s R_SP = s0 R_SP /\ s R_LR = s0 R_LR /\ s R_R4 = s0 R_R4.

Definition wmemchr_scan (s0 s : store) : Prop :=
  exists k, k <= s0 R_R2 /\
    s R_R3 = waddr (s0 R_R0) k /\ s R_R2 = (s0 R_R2) ⊖ k /\
    s R_R12 = s0 R_R1 /\ wprefix (s0 V_MEM32) (s0 R_R0) (s0 R_R1) k /\
    wmemchr_frame s0 s.

Definition wmemchr_probe (s0 s : store) : Prop :=
  exists k, k < s0 R_R2 /\
    s R_R3 = waddr (s0 R_R0) k /\ s R_R2 = (s0 R_R2) ⊖ k /\
    s R_R12 = s0 R_R1 /\ wprefix (s0 V_MEM32) (s0 R_R0) (s0 R_R1) k /\
    wmemchr_frame s0 s.

Definition wmemchr_post (s0 s : store) : Prop :=
  exists k, k <= s0 R_R2 /\
    wprefix (s0 V_MEM32) (s0 R_R0) (s0 R_R1) k /\
    ((k = s0 R_R2 /\ s R_R0 = 0) \/
     (k < s0 R_R2 /\ s R_R0 = waddr (s0 R_R0) k /\
      s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k] = s0 R_R1)) /\
    wmemchr_frame s0 s.

Definition wmemchr_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x5c444 => Some (s = s0)
      | 0x5c448 => Some (wmemchr_scan s0 s)
      | 0x5c44a => Some (wmemchr_probe s0 s)
      | 0x5c45a | 0x5c45e => Some (wmemchr_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition wmemchr_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => (a =? 0x5c45a) || (a =? 0x5c45e)
  | _ => false
  end.

Theorem wmemchr_nwc : forall s1 s2, wmemchr_armv7 s1 = wmemchr_armv7 s2.
Proof. reflexivity. Qed.

Theorem wmemchr_welltyped : welltyped_prog arm7typctx wmemchr_armv7.
Proof. exact welltyped. Qed.

Theorem wmemchr_preserves_memory :
  forall_endstates wmemchr_armv7 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem wmemchr_preserves_lr :
  forall_endstates wmemchr_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem wmemchr_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates wmemchr_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Theorem wmemchr_correct :
  forall prog (EXT : prog_subset wmemchr_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr wmemchr_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (wmemchr_invs s0) wmemchr_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL.
  pose proof (models_var R_R0 MDL) as P0.
  pose proof (models_var R_R1 MDL) as P1.
  pose proof (models_var R_R2 MDL) as P2.
  eapply satisfies_all_pmono with (p1 := wmemchr_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold wmemchr_invs.
    repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [x1 s1] t1 START. rewrite ENTRY in START.
    clear - s0 MDL P0 P1 P2 START.
    rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
    apply prove_invs.
    + simpl. rewrite ENTRY. arm7_step. reflexivity.
    + intros.
      erewrite startof_prefix in ENTRY; try eassumption.
      eapply models_at_invariant; try eassumption.
        apply wmemchr_welltyped.
      intro MDL1.
      clear - PRE MDL1 P0 P1 P2.
      destruct_inv 32 PRE.

      * simpl in PRE. subst s0. do 2 arm7_step.
        unfold wmemchr_scan, wmemchr_frame, waddr. exists 0.
        repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
        intros i HI. lia.

      * unfold wmemchr_scan, wmemchr_frame in PRE.
        destruct PRE as (k & KN & R3 & R2 & R12 & PREFIX & NB & MEM & SP & LR & R4C).
        arm7_step.
        -- apply N.eqb_eq in BC.
           rewrite !N.mod_small in BC by lia.
           assert (k = s0 R_R2) by lia. subst k. arm7_step.
           unfold wmemchr_post, wmemchr_frame. exists (s0 R_R2).
           repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
        -- apply N.eqb_neq in BC.
           rewrite !N.mod_small in BC by lia.
           assert (HK : k < s0 R_R2) by lia.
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
           all: try (rewrite (msub_sub 32 (s0 R_R2) k) by lia;
                     rewrite (msub_sub 32 (s0 R_R2) (k+1)) by lia;
                     rewrite !N.mod_small by lia; lia).
           replace (1+k) with (k+1) by lia.
           apply wprefix_succ; [exact PREFIX|].
           psimpl in BC.
           rewrite N.mod_small in BC by exact P1. exact BC.
Qed.
