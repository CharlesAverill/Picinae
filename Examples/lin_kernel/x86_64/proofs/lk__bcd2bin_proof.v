(* _bcd2bin -- convert a packed BCD byte to binary  (Linux 6.18.67, lib/bcd.c)

   SEMANTICS
   ---------
   _bcd2bin(val) = (val & 0x0f) + (val >> 4) * 10, computed over the low byte of the
   argument only.  No validation: nibbles above 9 are used as they are.

   SPECIFICATION (see ../POSTCONDITIONS.md, "_bcd2bin")
   ------------------------------------------------
     lib/bcd.c (no kernel-doc comment):
         unsigned _bcd2bin(unsigned char val)
         {
                 return (val & 0x0f) + (val >> 4) * 10;
         }
     include/linux/bcd.h: bcd2bin(x) calls _bcd2bin for non-constant x.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _bcd2bin at 0xffffffff81617640 (18 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__bcd2bin_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   DIL (low 8 bits of RDI) holds val; the ABI leaves bits 8-63 of RDI
            unspecified for an unsigned char argument, and the code ignores them.
   Output:  On return, RAX = val mod 16 + (val / 16) * 10 (at most 159, so upper
            bits are zero).
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   The main theorem, bcd2bin_correct, holds in any program that contains this
   function at its address (prog ⊇ lk__bcd2bin_amd64), so it composes with callers.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__bcd2bin_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.

Theorem bcd2bin_nwc: forall s2 s1, lk__bcd2bin_amd64 s1 = lk__bcd2bin_amd64 s2.
Proof. reflexivity. Qed.

Theorem bcd2bin_welltyped: welltyped_prog x64typctx lk__bcd2bin_amd64.
Proof. exact welltyped. Qed.

Theorem bcd2bin_preserves_memory:
  forall_endstates lk__bcd2bin_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem bcd2bin_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__bcd2bin_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition bcd2bin_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81617651 => true
  | _ => false
  end | _ => false end.

Definition bcd2bin_spec (v:N) := v mod 16 + (v / 16) * 10.

Definition bcd2bin_invs (v rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81617640 => Some (s R_RDI mod 2^8 = v /\ s R_RSP = rsp)
  | 0xffffffff81617651 => Some (s R_RAX = bcd2bin_spec v /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem bcd2bin_correct_lift:
  forall s t s' x' v rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81617640,s))
         (MDL: models x64typctx s)
         (V: s R_RDI mod 2^8 = v) (RSP: s R_RSP = rsp),
  satisfies_all lk__bcd2bin_amd64 (bcd2bin_invs v rsp) bcd2bin_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [V RSP].
  repeat x64_step.
  split; [|assumption].
  subst v. unfold bcd2bin_spec. rewrite N.shiftr_div_pow2.
  change (2^4) with 16. change (2^8) with 256. lia.
Qed.

(* The same, inside any program that contains the lifted function. *)
Theorem bcd2bin_correct:
  forall prog (SUB: lk__bcd2bin_amd64 ⊆2 prog)
         s t s' x' v rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81617640,s))
         (MDL: models x64typctx s)
         (V: s R_RDI mod 2^8 = v) (RSP: s R_RSP = rsp),
  satisfies_all prog (bcd2bin_invs v rsp) bcd2bin_exit ((x',s')::t).
Proof. intros. lift_to_prog lk__bcd2bin_amd64 bcd2bin_invs bcd2bin_correct_lift. Qed.

(* Sanity: 0x42 -> 42, 0x99 -> 99. *)
Example bcd2bin_ex1: bcd2bin_spec 0x42 = 42. Proof. reflexivity. Qed.
Example bcd2bin_ex2: bcd2bin_spec 0x99 = 99. Proof. reflexivity. Qed.
