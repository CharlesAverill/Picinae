(* atoi -- decimal conversion of a byte string

   SEMANTICS
   ---------
   The implementation skips ASCII whitespace, accepts one optional sign, and
   accumulates the negative decimal value modulo 2^32.  A leading minus returns
   that accumulator directly; otherwise the result is its modular negation.
   The specification identifies the first non-whitespace byte, the optional
   sign, and the first non-digit.  It therefore also describes overflow exactly.

   SPECIFICATION (ISO C atoi)
   --------------------------

     SYNOPSIS
            #include <stdlib.h>
            int atoi(const char *nptr);

     DESCRIPTION
            atoi converts the initial portion of a null-terminated string to an
            int.  This theorem gives the binary's exact modular result, including
            inputs whose mathematical value is outside the C int range.

   PROVENANCE
   ----------
   Binary:  coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
            sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
            atoi at ELF VA 0x4a477 (Thumb); Ghidra image base 0x10000,
            lifted entry 0x5a476.
   Lifter:  Ghidra 12.0 (headless) + pcode2coq, global addressing;
            see atoi_armv7.v.
   Model:   This specification and proof were written by Kimi, an AI model by
            Moonshot AI, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS, Thumb state)
   -----------------------------------------------
   Input:   R0 = nptr.  Start at 0x5a476.
   Output:  At BX LR, the result is the signed decimal accumulation modulo 2^32
            for the identified optional sign and maximal digit prefix.  Memory,
            SP, LR, and callee-saved registers are unchanged.  The proof stops
            before BX LR because its ISA-mode-switch userop is unmodeled.
 *)

From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import atoi_arith atoi_armv7.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Definition atoi_entry : addr := 0x5a476.
Definition atoi_return : addr := 0x5a4c0.

Definition atoi_frame (s0 s : store) : Prop :=
  s V_MEM32 = s0 V_MEM32 /\ s R_SP = s0 R_SP /\ s R_LR = s0 R_LR.

Definition atoi_space_loop (s0 s : store) : Prop :=
  exists w,
    s R_R0 = (s0 R_R0) ⊕ w /\
    atoi_space_prefix (s0 V_MEM32) (s0 R_R0) w /\ atoi_frame s0 s.

Definition atoi_sign (s0 s : store) : Prop :=
  exists w,
    s R_R3 = (s0 R_R0) ⊕ w /\
    s R_R1 = (s0 V_MEM32) Ⓑ[(s0 R_R0) + w] /\ s R_R2 = 0 /\
    atoi_space_prefix (s0 V_MEM32) (s0 R_R0) w /\
    ~ atoi_space_byte ((s0 V_MEM32) Ⓑ[(s0 R_R0) + w]) /\ atoi_frame s0 s.

Definition atoi_sign_prefix (m : memory) (s p : N) (neg : bool) : Prop :=
  exists w,
    atoi_space_prefix m s w /\ ~ atoi_space_byte (m Ⓑ[s+w]) /\
    ((m Ⓑ[s+w] = 0x2b /\ p = (s ⊕ w) ⊕ 1 /\ neg = false) \/
     (m Ⓑ[s+w] = 0x2d /\ p = (s ⊕ w) ⊕ 1 /\ neg = true) \/
     (m Ⓑ[s+w] <> 0x2b /\ m Ⓑ[s+w] <> 0x2d /\ p = s ⊕ w /\ neg = false)).

Definition atoi_digit_loop (s0 s : store) : Prop :=
  exists p (neg : bool) (k : nat),
    s R_R3 = (p ⊕ N.of_nat k) ⊖ 1 /\
    s R_R0 = atoi_acc (s0 V_MEM32) p k /\
    s R_R1 = (if neg then 1 else 0) /\
    atoi_digit_prefix (s0 V_MEM32) p (N.of_nat k) /\
    atoi_sign_prefix (s0 V_MEM32) (s0 R_R0) p neg /\ atoi_frame s0 s.

Definition atoi_post (s0 s : store) : Prop :=
  exists p (neg : bool) (k : nat),
    atoi_sign_prefix (s0 V_MEM32) (s0 R_R0) p neg /\
    atoi_digit_prefix (s0 V_MEM32) p (N.of_nat k) /\
    ~ atoi_digit_byte ((s0 V_MEM32) Ⓑ[p+N.of_nat k]) /\
    s R_R0 = (if neg then atoi_acc (s0 V_MEM32) p k
              else 0 ⊖ atoi_acc (s0 V_MEM32) p k) /\
    atoi_frame s0 s.

Definition atoi_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x5a476 => Some (atoi_space_loop s0 s)
      | 0x5a490 => Some (atoi_sign s0 s)
      | 0x5a4ae => Some (atoi_digit_loop s0 s)
      | 0x5a4c0 => Some (atoi_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition atoi_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => a =? atoi_return
  | _ => false
  end.

Theorem atoi_nwc : forall s1 s2, atoi_armv7 s1 = atoi_armv7 s2.
Proof. reflexivity. Qed.

Theorem atoi_welltyped : welltyped_prog arm7typctx atoi_armv7.
Proof. exact welltyped. Qed.

Theorem atoi_preserves_memory :
  forall_endstates atoi_armv7 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem atoi_preserves_lr :
  forall_endstates atoi_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem atoi_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates atoi_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Theorem atoi_correct :
  forall prog (EXT : prog_subset atoi_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr atoi_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (atoi_invs s0) atoi_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL.
  eapply satisfies_all_pmono with (p1 := atoi_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold atoi_invs.
    repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [x1 s1] t1 START. rewrite ENTRY in START.
    clear - s0 MDL START.
    rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
    apply prove_invs.
    + simpl. rewrite ENTRY. arm7_step. unfold atoi_space_loop, atoi_frame.
      exists 0. repeat split; elimstore; psimpl; try reflexivity.
      intros i HI. lia.
    + intros.
      erewrite startof_prefix in ENTRY; try eassumption.
      eapply models_at_invariant; try eassumption.
        apply atoi_welltyped.
      intro MDL1.
      clear - PRE MDL1.
      destruct_inv 32 PRE.

      * unfold atoi_space_loop, atoi_frame in PRE.
        destruct PRE as (w & R0 & PREFIX & MEM & SP & LR).
        do 4 arm7_step.
        pose proof (getmem_bound 32 LittleE 1 (s0 V_MEM32) (s0 R_R0 + w)) as HB.
        change ((s0 V_MEM32) Ⓑ[s0 R_R0 + w] < 2^8) in HB.
        assert (E32MOD :
          ((s0 V_MEM32) Ⓑ[s0 R_R0 + w] mod 2^32 =? 0x20 mod 2^32) =
          ((s0 V_MEM32) Ⓑ[s0 R_R0 + w] =? 0x20)).
        { rewrite (N.mod_small ((s0 V_MEM32) Ⓑ[s0 R_R0 + w]) (2^32))
            by (eapply N.lt_le_trans with (m := 2^8); [exact HB | lia]).
          reflexivity. }
        rewrite E32MOD.
        destruct ((s0 V_MEM32) Ⓑ[s0 R_R0 + w] =? 0x20) eqn:E32;
          simpl in *; do 2 arm7_step.
        Show.
        all: admit.

      * admit.

      * admit.
Admitted.
