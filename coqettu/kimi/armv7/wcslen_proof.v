(* wcslen -- length of a zero-terminated array of 32-bit words

   Input: R0 = s.  The result is the arithmetic right shift by two of the
   modular byte difference between the first NUL word and s.  An existential
   first-hit index k records that all preceding words are nonzero and word k
   is zero.  Thus the result is k whenever 4*k < 2^31.  Memory, SP, LR, and
   callee-saved registers are preserved.

   Binary: coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
   sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
   wcslen at lifted entry 0x5c0c2.  Ghidra 12.0 + pcode2coq.
   Specification and proof by Kimi, machine-checked by Rocq.  The proof stops
   before BX LR because its ISA-mode-switch userop is unmodeled.
 *)

From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_common armv7_wide wcslen_armv7.
Import ARM7Notations.
Open Scope N.

Definition wcslen_entry : addr := 0x5c0c2.
Definition wcslen_return : addr := 0x5c0d2.

Definition wcslen_frame (s0 s : store) : Prop :=
  s V_MEM32 = s0 V_MEM32 /\ s R_SP = s0 R_SP /\ s R_LR = s0 R_LR.

Definition wcslen_scan (s0 s : store) : Prop :=
  exists k, s R_R3 = waddr (s0 R_R0) k /\ s R_R0 = s0 R_R0 /\
    wprefix (s0 V_MEM32) (s0 R_R0) 0 k /\ wcslen_frame s0 s.

Definition wcslen_found (s0 s : store) : Prop :=
  exists k, s R_R2 = waddr (s0 R_R0) k /\ s R_R0 = s0 R_R0 /\
    wprefix (s0 V_MEM32) (s0 R_R0) 0 k /\
    s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k] = 0 /\ wcslen_frame s0 s.

Definition wcslen_post (s0 s : store) : Prop :=
  exists k, s R_R0 = ashiftr 32 (waddr (s0 R_R0) k ⊖ s0 R_R0) 2 /\
    wprefix (s0 V_MEM32) (s0 R_R0) 0 k /\
    s0 V_MEM32 Ⓓ[waddr (s0 R_R0) k] = 0 /\ wcslen_frame s0 s.

Definition wcslen_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x5c0c2 => Some (s = s0)
      | 0x5c0c4 => Some (wcslen_scan s0 s)
      | 0x5c0ce => Some (wcslen_found s0 s)
      | 0x5c0d2 => Some (wcslen_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition wcslen_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => a =? wcslen_return
  | _ => false
  end.

Theorem wcslen_nwc : forall s1 s2, wcslen_armv7 s1 = wcslen_armv7 s2.
Proof. reflexivity. Qed.

Theorem wcslen_welltyped : welltyped_prog arm7typctx wcslen_armv7.
Proof. exact welltyped. Qed.

Theorem wcslen_preserves_memory :
  forall_endstates wcslen_armv7 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem wcslen_preserves_lr :
  forall_endstates wcslen_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem wcslen_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates wcslen_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Theorem wcslen_correct :
  forall prog (EXT : prog_subset wcslen_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr wcslen_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (wcslen_invs s0) wcslen_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL.
  eapply satisfies_all_pmono with (p1 := wcslen_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold wcslen_invs.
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
        apply wcslen_welltyped.
      intro MDL1.
      clear - PRE MDL1.
      destruct_inv 32 PRE.

      * simpl in PRE. subst s0. arm7_step.
        unfold wcslen_scan, wcslen_frame, waddr. exists 0.
        repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
        intros i HI. lia.

      * unfold wcslen_scan, wcslen_frame in PRE.
        destruct PRE as (k & R3 & R0 & PREFIX & MEM & SP & LR).
        do 4 arm7_step. arm7_step.
        -- apply N.eqb_eq in BC. unfold wcslen_found, wcslen_frame.
           exists k. repeat split; elimstore; psimpl; try assumption; try reflexivity.
        -- apply N.eqb_neq in BC. unfold wcslen_scan, wcslen_frame.
           exists (k+1). repeat split; elimstore; psimpl; try assumption; try reflexivity.
           all: try (unfold waddr; psimpl; nia).
           replace (1+k) with (k+1) by lia.
           apply wprefix_succ; [exact PREFIX|].
           psimpl in BC. exact BC.

      * unfold wcslen_found, wcslen_frame in PRE.
        destruct PRE as (k & R2 & R0 & PREFIX & ZERO & MEM & SP & LR).
        do 2 arm7_step. unfold wcslen_post, wcslen_frame.
        exists k. repeat split; elimstore; psimpl; try assumption; try reflexivity.
Qed.
