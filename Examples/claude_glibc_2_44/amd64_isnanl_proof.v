(* isnanl -- test whether a long double is a NaN

   SEMANTICS
   ---------
   isnanl(x) is nonzero for a NaN: exponent all ones and a nonzero fraction
   (the significand without its integer bit).  glibc also returns nonzero
   for x87 "unnormals": a nonzero exponent with the explicit integer bit
   clear.  The CPU rejects those encodings as invalid operands, so glibc
   classes them with NaNs.  The function computes, without branches,
     ((-(2e) & ~hi) >> 31) | ((0xfffe - (2e | f)) >> 16)
   where e = exp80 se and f = [fraction <> 0].  The first term is 1 for an
   unnormal; the second is 0xffff for a NaN (or pseudo-NaN).

   SPECIFICATION (man 3 isnan, Linux man-pages 5.10, Ubuntu 22.04)
   ---------------------------------------------------------------

     int isnanl(long double x);

     The isnan() functions return a nonzero value if x is a NaN, and 0
     otherwise.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_isnanl_proof.v (the glibc 2.35 proof of isnanl_amd64)
   by repair/port_proof.py.  Unchanged instructions: 22 of 24.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0x141040 -> 0x144ca0, 0x141086 -> 0x144ce9
   Hand changes: 2.44 builds a frame (PUSH RBP; MOV RBP,RSP; loads via
     [RBP+0x10], [RBP+0x18]; POP RBP) where 2.35 read [RSP+8] directly.
     * exit invariant: memory is now m [Ⓠ rsp ⊖ 8 := rbp] (the pushed RBP in
       the red zone below the return address) and RBP = rbp is added; the
       entry invariant and the theorem take the new parameter rbp
       (hypothesis RBP: s R_RBP = rbp); the proof destructs [MEM [RSP RBP]]
       and ends with `repeat split` instead of `split; reflexivity || assumption`.
     * isnanl_preserves_callee_saved: RBP dropped from the noassign list
       (POP RBP assigns it); RBP = rbp at the exit is now part of
       isnanl_correct instead.
     * Output text below updated.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol isnanl at Ghidra address 0x144ca0 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see isnanl_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   the long double x is passed in memory at RSP+8 (at entry):
            lo = m Ⓓ[8+rsp] and hi = m Ⓓ[12+rsp] are the 64-bit significand
            (bit 31 of hi is the explicit integer bit), se = m Ⓦ[16+rsp] holds
            the sign (bit 15) and the biased exponent (exp80 se = bits 0..14).
   Output:  RAX = isnanl_spec lo hi se (amd64_ieee.v):
              (1 if exp80 se <> 0 and bit 31 of hi is clear, else 0)
            | (0xffff if exp80 se = 0x7fff and (hi mod 2^31 | lo) <> 0, else 0).
            So RAX <> 0 exactly for NaNs, pseudo-NaNs and unnormals.
            RSP and RBP are restored; memory is unchanged except the 8 bytes
            at RSP-8 (below the return address), which hold the saved RBP.
 *)

Require Import Picinae_amd64.
Require Import isnanl_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common amd64_ieee.
Import ListNotations.
Open Scope N.

Theorem isnanl_nwc: forall s2 s1, isnanl_amd64 s1 = isnanl_amd64 s2.
Proof. reflexivity. Qed.

Theorem isnanl_welltyped: welltyped_prog x64typctx isnanl_amd64.
Proof. Picinae_typecheck. Qed.

Theorem isnanl_preserves_callee_saved:
  forall v, In v [R_RBX; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates isnanl_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.


Definition isnanl_exit (t:trace) :=
  match t with (Addr 0x144ce9,_)::_ => true | _ => false end.

Definition isnanl_invs (m:memory) (rbp rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x144ca0 => Some (s V_MEM64 = m /\ s R_RSP = rsp /\ s R_RBP = rbp)
  | 0x144ce9 => Some (s R_RAX = isnanl_spec (m Ⓓ[8 + rsp]) (m Ⓓ[12 + rsp]) (m Ⓦ[16 + rsp]) /\ s R_RSP = rsp /\
                      s V_MEM64 = m [Ⓠ rsp ⊖ 8 := rbp] /\ s R_RBP = rbp)
  | _ => None
  end | _ => None end.

Theorem isnanl_correct:
  forall s t s' x' m rbp rsp
         (ENTRY: startof t (x',s') = (Addr 0x144ca0, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RSP: s R_RSP = rsp) (RBP: s R_RBP = rbp),
  satisfies_all isnanl_amd64 (isnanl_invs m rbp rsp) isnanl_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply isnanl_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [MEM [RSP RBP]].
  repeat x64_step.
  split. apply isnanl_bits; apply (getmem_bound 64 LittleE 4).
  repeat split.
Time Qed.
