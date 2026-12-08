(* isnan -- IEEE-754 classification

   SEMANTICS
   ---------
   isnan(x) returns nonzero iff x is a NaN.  glibc tests the bit pattern of
   the double in XMM0 with integer arithmetic: with a = bits & ~sign,
   (0x7ff0000000000000 - a) >> 63 is 1 exactly when a exceeds +inf's pattern,
   that is when the exponent is all ones and the mantissa is nonzero.

   SPECIFICATION (Linux man-pages 5.10, Ubuntu 22.04)
   --------------------------------------------------

     int isnan(double x);

     isnan() returns a nonzero value if x is a NaN (not a number), and 0
     otherwise.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_isnan_proof.v (the glibc 2.35 proof of isnan_amd64)
   by repair/port_proof.py.  Unchanged instructions: 7 of 7 (identical code).
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0x1413d0 -> 0x145020, 0x1413ef -> 0x14503f
   Hand changes: none.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol isnan at Ghidra address 0x145020 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see isnan_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   XMM0 holds x; its low 64 bits are the binary64 pattern.
   Output:  RAX = 1 if x is a NaN (exp64 = 2047, man64 <> 0), else 0.
            RSP and memory are unchanged.
 *)

Require Import Picinae_amd64.
Require Import isnan_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common amd64_ieee.
Import ListNotations.
Open Scope N.

Theorem isnan_nwc: forall s2 s1, isnan_amd64 s1 = isnan_amd64 s2.
Proof. reflexivity. Qed.

Theorem isnan_welltyped: welltyped_prog x64typctx isnan_amd64.
Proof. Picinae_typecheck. Qed.

Theorem isnan_preserves_memory:
  forall_endstates isnan_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem isnan_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates isnan_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition isnan_exit (t:trace) :=
  match t with (Addr 0x14503f,_)::_ => true | _ => false end.

Definition isnan_invs (m:memory) (x rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x145020 => Some (s R_YMM0 = x /\ s V_MEM64 = m /\ s R_RSP = rsp)
  | 0x14503f => Some (s R_RAX = (if is_nan64 x then 1 else 0) /\ s R_RSP = rsp /\ s V_MEM64 = m)
  | _ => None
  end | _ => None end.

Theorem isnan_correct:
  forall s t s' x' m x rsp
         (ENTRY: startof t (x',s') = (Addr 0x145020, s))
         (MDL: models x64typctx s)
         (X: s R_YMM0 = x)  (MEM: s V_MEM64 = m) (RSP: s R_RSP = rsp) ,
  satisfies_all isnan_amd64 (isnan_invs m x rsp) isnan_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply isnan_welltyped. intro MDL1.
  clear - PRE MDL1 . rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [X [MEM RSP]].
  repeat x64_step.
  split; [|split; [assumption | exact MEM]].
  rewrite shr_msub64, nan64_iff. reflexivity.
  change (2^63) with 9223372036854775808. lia. apply N.mod_lt. discriminate.
Qed.
