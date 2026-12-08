(* wmemset -- fill an array of 32-bit words

   Input: R0 = s, R1 = c, R2 = n.  At BX LR, R0 = s and memory contains c
   in each of the n words beginning at s.  SP, LR, and callee-saved registers
   are preserved; the post-memory is defined recursively by wsetmem.

   Binary: coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
   sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
   wmemset at lifted entry 0x5c4dc.  Ghidra 12.0 + pcode2coq.
   Specification and proof by Kimi, machine-checked by Rocq.  The proof stops
   before BX LR because its ISA-mode-switch userop is unmodeled.
 *)

From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_common armv7_wide wmemset_armv7.
Import ARM7Notations.
Open Scope N.

Definition wmemset_entry : addr := 0x5c4dc.
Definition wmemset_return : addr := 0x5c4ea.

Fixpoint wsetmem (n : nat) (m : memory) (s c : N) : memory :=
  match n with
  | O => m
  | S k => setmem 32 LittleE 4 (wsetmem k m s c) (waddr s (N.of_nat k)) c
  end.

Definition wmemset_frame (s0 s : store) : Prop :=
  s0 R_R2 < 2^32 /\ s R_SP = s0 R_SP /\ s R_LR = s0 R_LR.

Definition wmemset_loop (s0 s : store) : Prop :=
  exists k, N.of_nat k <= s0 R_R2 /\
    s R_R0 = s0 R_R0 /\ s R_R1 = s0 R_R1 /\
    s R_R2 = (s0 R_R2) ⊖ N.of_nat k /\ s R_R3 = waddr (s0 R_R0) (N.of_nat k) /\
    s V_MEM32 = wsetmem k (s0 V_MEM32) (s0 R_R0) (s0 R_R1) /\
    wmemset_frame s0 s.

Definition wmemset_post (s0 s : store) : Prop :=
  s R_R0 = s0 R_R0 /\
  s V_MEM32 = wsetmem (N.to_nat (s0 R_R2)) (s0 V_MEM32) (s0 R_R0) (s0 R_R1) /\
  wmemset_frame s0 s.

Definition wmemset_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x5c4dc => Some (s = s0)
      | 0x5c4e6 => Some (wmemset_loop s0 s)
      | 0x5c4ea => Some (wmemset_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition wmemset_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => a =? wmemset_return
  | _ => false
  end.

Theorem wmemset_nwc : forall s1 s2, wmemset_armv7 s1 = wmemset_armv7 s2.
Proof. reflexivity. Qed.

Theorem wmemset_welltyped : welltyped_prog arm7typctx wmemset_armv7.
Proof. exact welltyped. Qed.

Theorem wmemset_preserves_lr :
  forall_endstates wmemset_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem wmemset_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates wmemset_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Theorem wmemset_correct :
  forall prog (EXT : prog_subset wmemset_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr wmemset_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (wmemset_invs s0) wmemset_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL.
  pose proof (models_var R_R2 MDL) as P2.
  eapply satisfies_all_pmono with (p1 := wmemset_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold wmemset_invs.
    repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [x1 s1] t1 START. rewrite ENTRY in START.
    clear - s0 MDL P2 START.
    rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
    apply prove_invs.
    + simpl. rewrite ENTRY. arm7_step. reflexivity.
    + intros.
      erewrite startof_prefix in ENTRY; try eassumption.
      eapply models_at_invariant; try eassumption.
        apply wmemset_welltyped.
      intro MDL1.
      clear - PRE MDL1 P2.
      destruct_inv 32 PRE.

      * simpl in PRE. subst s0. do 2 arm7_step.
        unfold wmemset_loop, wmemset_frame, waddr. exists 0%nat.
        repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.

      * unfold wmemset_loop, wmemset_frame in PRE.
        destruct PRE as (k & KN & R0 & R1 & R2 & R3 & MEM & NB & SP & LR).
        do 2 arm7_step.
        -- apply N.eqb_eq in BC. rewrite !N.mod_small in BC by lia.
           assert (HK : N.of_nat k = s0 R_R2).
           { lia. }
           assert (HK' : k = N.to_nat (s0 R_R2)).
           { apply Nat2N.inj. rewrite N2Nat.id. exact HK. }
           subst k. unfold wmemset_post, wmemset_frame.
           repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
        -- apply N.eqb_neq in BC. rewrite !N.mod_small in BC by lia.
           assert (HK : N.of_nat k < s0 R_R2) by lia.
           do 2 arm7_step. unfold wmemset_loop, wmemset_frame, wsetmem.
           exists (S k). repeat split; elimstore; psimpl; try assumption; try reflexivity.
           all: try (rewrite Nat2N.inj_succ; try lia).
           all: try (unfold waddr; psimpl; nia).
           all: try (rewrite (msub_sub 32 (s0 R_R2) (N.of_nat k)) by lia;
                     rewrite (msub_sub 32 (s0 R_R2) (N.of_nat (S k))) by lia;
                     rewrite Nat2N.inj_succ; rewrite !N.mod_small by lia; lia).
Qed.
