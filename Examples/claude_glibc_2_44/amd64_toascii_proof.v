(* toascii -- convert character to ASCII

   SEMANTICS
   ---------
   toascii clears every bit of its int argument except the low 7, producing
   a value in [0, 127].

   SPECIFICATION (man 3 toascii, Linux man-pages, Ubuntu 22.04)
   -------------------------------------------------------------
     SYNOPSIS
            #include <ctype.h>
            int toascii(int c);

     DESCRIPTION
            toascii()  converts c to a 7-bit unsigned char value that fits into the
            ASCII character set, by clearing the high-order bits.

     RETURN VALUE
            The value returned is that of the converted character.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_toascii_proof.v (the glibc 2.35 proof of toascii_amd64)
   by repair/port_proof.py.  Unchanged instructions: 4 of 4 (identical code).
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x13bee0, 9 -> 0x13bee9
   Hand changes: none.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol toascii at Ghidra address 0x13bee0 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see toascii_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   EDI (low 32 bits of RDI) holds c.
   Output:  On return, RAX = c & 0x7f; in particular EAX (the int result) is the
            low 7 bits of c and lies in [0, 127].
   Frame:   RSP is unchanged at the RET, so control returns to the caller's
            return address.  Memory is not modified.  No callee-saved register
            (RBX, RBP, R12-R15) is modified.
 *)

Require Import Picinae_amd64.
Require Import toascii_amd64.
Import X64Notations.
From Stdlib Require Import NArith List.
Import ListNotations.
Open Scope N.

Theorem toascii_nwc: forall s2 s1, toascii_amd64 s1 = toascii_amd64 s2.
Proof. reflexivity. Qed.

Theorem toascii_welltyped: welltyped_prog x64typctx toascii_amd64.
Proof. Picinae_typecheck. Qed.

Theorem toascii_preserves_memory:
  forall_endstates toascii_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem toascii_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates toascii_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* The RET is at offset 9. *)
Definition toascii_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x13bee9 => true
  | _ => false
  end | _ => false end.

Definition postcondition (c rsp:N) (s:store) :=
  s R_RAX = c .& 127 /\ s R_RSP = rsp.

Definition toascii_invs (c rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x13bee0 => Some (s R_RDI mod 2^32 = c /\ s R_RSP = rsp)
  | 0x13bee9 => Some (postcondition c rsp s)
  | _ => None
  end | _ => None end.

Theorem toascii_correct:
  forall s t s' x' c rsp
         (ENTRY: startof t (x',s') = (Addr 0x13bee0,s))
         (MDL: models x64typctx s)
         (C: s R_RDI mod 2^32 = c) (RSP: s R_RSP = rsp),
  satisfies_all toascii_amd64 (toascii_invs c rsp) toascii_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply toascii_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  destruct PRE as [C RSP].
  repeat x64_step.
  split; [|assumption].
  rewrite <- C, N_mod_mod_pow by discriminate. reflexivity.
Qed.
