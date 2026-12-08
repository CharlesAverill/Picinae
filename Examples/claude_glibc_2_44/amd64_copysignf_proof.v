(* copysignf -- copy sign

   SEMANTICS
   ---------
   copysignf(x, y) returns a float with the magnitude of x and the sign of
   y.  glibc 2.44 ANDs XMM0 with the 16-byte mask {0x7fffffff,0,0,0},
   ANDs XMM1 with {0x80000000,0,0,0} and ORs the two.  The masks live in
   .rodata; the theorem takes their low dwords (the only bits the result's
   low 32 bits depend on) as a precondition on memory.

   SPECIFICATION (Linux man-pages 5.10, Ubuntu 22.04)
   --------------------------------------------------

     float copysignf(float x, float y);

     These functions return a value whose absolute value matches that of x,
     but whose sign bit matches that of y.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_copysignf_proof.v (the glibc 2.35 proof of copysignf_amd64)
   by repair/port_proof.py.  Unchanged instructions: 2 of 6.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0x141810 -> 0x145310, 0x141825 -> 0x145325
   Hand changes: 2.44 replaces MOVSS XMM3,[0x2cc880]; ANDPS; ANDNPS; ORPS by
     ANDPS XMM0,[0x2eac40]; ANDPS XMM1,[0x2eac50]; ORPS XMM0,XMM1.
     * precondition MK (m Ⓓ[0x2cc880] = 0x7fffffff) replaced by
       MK1: m Ⓓ[0x2eac40] = 0x7fffffff and MK2: m Ⓓ[0x2eac50] = 0x80000000.
       The two 16-byte masks were read from the lifted binary in the Ghidra
       project: ff ff ff 7f 00.. and 00 00 00 80 00.. (12 zero bytes each).
     * proof tail: rewrite MK1, MK2; y .& 0x80000000 is now literal, so the
       N.lnot/land_comm steps are gone.
     * SEMANTICS, Input and Output text updated (the upper bits of the
       result are now zero, not y's).

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol copysignf at Ghidra address 0x145310 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see copysignf_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   XMM0 holds x, XMM1 holds y; memory m holds the dword 0x7fffffff
            at 0x2eac40 and 0x80000000 at 0x2eac50 (read-only data).
   Output:  the low 32 bits of YMM0 are (x & 0x7fffffff) | (y & 0x80000000):
            bits 0-30 of x and bit 31 of y.  (Bits 32-127 are zero, since
            both masks have zero upper lanes.)  RSP and memory are unchanged.
 *)

Require Import Picinae_amd64.
Require Import copysignf_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common amd64_ieee.
Import ListNotations.
Open Scope N.

Theorem copysignf_nwc: forall s2 s1, copysignf_amd64 s1 = copysignf_amd64 s2.
Proof. reflexivity. Qed.

Theorem copysignf_welltyped: welltyped_prog x64typctx copysignf_amd64.
Proof. Picinae_typecheck. Qed.

Theorem copysignf_preserves_memory:
  forall_endstates copysignf_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem copysignf_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates copysignf_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition copysignf_exit (t:trace) :=
  match t with (Addr 0x145325,_)::_ => true | _ => false end.

Definition copysignf_invs (m:memory) (x y rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x145310 => Some (s R_YMM0 = x /\ s R_YMM1 = y /\ s V_MEM64 = m /\ s R_RSP = rsp)
  | 0x145325 => Some (s R_YMM0 mod 2^32 = x .& 0x7fffffff .| y .& 0x80000000 /\ s R_RSP = rsp /\ s V_MEM64 = m)
  | _ => None
  end | _ => None end.

Theorem copysignf_correct:
  forall s t s' x' m x y rsp
         (ENTRY: startof t (x',s') = (Addr 0x145310, s))
         (MDL: models x64typctx s)
         (X: s R_YMM0 = x) (Y: s R_YMM1 = y) (MEM: s V_MEM64 = m) (RSP: s R_RSP = rsp) (MK1: m Ⓓ[0x2eac40] = 0x7fffffff) (MK2: m Ⓓ[0x2eac50] = 0x80000000),
  satisfies_all copysignf_amd64 (copysignf_invs m x y rsp) copysignf_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply copysignf_welltyped. intro MDL1.
  clear - PRE MDL1 MK1 MK2. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [X [Y [MEM RSP]]].
  repeat x64_step.
  rewrite MK1, MK2. split; [|split; first [reflexivity | assumption]].
  change 2147483647 with (N.ones 31). rewrite N.land_ones. reflexivity.
Qed.
