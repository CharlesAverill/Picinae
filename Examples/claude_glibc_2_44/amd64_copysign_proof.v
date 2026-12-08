(* copysign -- copy sign

   SEMANTICS
   ---------
   copysign(x, y) returns a value with the magnitude of x and the sign of
   y.  glibc ANDs XMM0 with othermask (0x7fffffffffffffff in its low
   quadword) and XMM1 with signmask (0x8000000000000000), then ORs them.
   The masks live in .rodata; the theorem takes their values as a
   precondition on memory.

   SPECIFICATION (Linux man-pages 5.10, Ubuntu 22.04)
   --------------------------------------------------

     double copysign(double x, double y);

     These functions return a value whose absolute value matches that of x,
     but whose sign bit matches that of y.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_copysign_proof.v (the glibc 2.35 proof of copysign_amd64)
   by repair/port_proof.py.  Unchanged instructions: 5 of 5 (identical code).
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0x141420 -> 0x144ef0, 0x141438 -> 0x144f08
   Moved data / external addresses (from aligned instructions):
     0x2e2080 -> 0x2eac30, 0x2e2090 -> 0x2eac20
   Hand changes: none.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol copysign at Ghidra address 0x144ef0 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see copysign_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   XMM0 holds x, XMM1 holds y; memory m holds othermask at
            0x2eac20 and signmask at 0x2eac30 (read-only data).
   Output:  the low 64 bits of YMM0 are (x & 0x7fffffffffffffff) |
            (y & 0x8000000000000000): bits 0-62 of x and bit 63 of y.  RSP and
            memory are unchanged.
 *)

Require Import Picinae_amd64.
Require Import copysign_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common amd64_ieee.
Import ListNotations.
Open Scope N.

Theorem copysign_nwc: forall s2 s1, copysign_amd64 s1 = copysign_amd64 s2.
Proof. reflexivity. Qed.

Theorem copysign_welltyped: welltyped_prog x64typctx copysign_amd64.
Proof. Picinae_typecheck. Qed.

Theorem copysign_preserves_memory:
  forall_endstates copysign_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem copysign_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates copysign_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition copysign_exit (t:trace) :=
  match t with (Addr 0x144f08,_)::_ => true | _ => false end.

Definition copysign_invs (m:memory) (x y rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x144ef0 => Some (s R_YMM0 = x /\ s R_YMM1 = y /\ s V_MEM64 = m /\ s R_RSP = rsp)
  | 0x144f08 => Some (s R_YMM0 mod 2^64 = x .& 0x7fffffffffffffff .| y .& 0x8000000000000000 /\ s R_RSP = rsp /\ s V_MEM64 = m)
  | _ => None
  end | _ => None end.

Theorem copysign_correct:
  forall s t s' x' m x y rsp
         (ENTRY: startof t (x',s') = (Addr 0x144ef0, s))
         (MDL: models x64typctx s)
         (X: s R_YMM0 = x) (Y: s R_YMM1 = y) (MEM: s V_MEM64 = m) (RSP: s R_RSP = rsp) (OM: m Ⓠ[0x2eac20] = 0x7fffffffffffffff) (SM: m Ⓠ[0x2eac30] = 0x8000000000000000),
  satisfies_all copysign_amd64 (copysign_invs m x y rsp) copysign_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply copysign_welltyped. intro MDL1.
  clear - PRE MDL1 OM SM. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [X [Y [MEM RSP]]].
  repeat x64_step.
  rewrite OM, SM. split; [|split; first [reflexivity | assumption]].
  change 9223372036854775807 with (N.ones 63). rewrite N.land_ones. reflexivity.
Qed.
