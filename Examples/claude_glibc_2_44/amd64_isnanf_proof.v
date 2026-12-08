(* isnanf -- IEEE-754 classification

   SEMANTICS
   ---------
   isnanf(x) returns nonzero iff the float x is a NaN.  glibc computes
   (0x7f800000 - (bits & 0x7fffffff)) >> 31 in 32-bit arithmetic.

   SPECIFICATION (Linux man-pages 5.10, Ubuntu 22.04)
   --------------------------------------------------

     int isnanf(float x);

     isnan() returns a nonzero value if x is a NaN (not a number), and 0
     otherwise.  (isnanf is the float version.)

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_isnanf_proof.v (the glibc 2.35 proof of isnanf_amd64)
   by repair/port_proof.py.  Unchanged instructions: 7 of 7 (identical code).
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0x1417d0 -> 0x145400, 0x1417e8 -> 0x145418
   Hand changes: none.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol isnanf at Ghidra address 0x145400 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see isnanf_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   XMM0 holds x; its low 32 bits are the binary32 pattern.
   Output:  RAX = 1 if x is a NaN (exp32 = 255, man32 <> 0), else 0.
            RSP and memory are unchanged.
 *)

Require Import Picinae_amd64.
Require Import isnanf_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common amd64_ieee.
Import ListNotations.
Open Scope N.

Theorem isnanf_nwc: forall s2 s1, isnanf_amd64 s1 = isnanf_amd64 s2.
Proof. reflexivity. Qed.

Theorem isnanf_welltyped: welltyped_prog x64typctx isnanf_amd64.
Proof. Picinae_typecheck. Qed.

Theorem isnanf_preserves_memory:
  forall_endstates isnanf_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem isnanf_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates isnanf_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition isnanf_exit (t:trace) :=
  match t with (Addr 0x145418,_)::_ => true | _ => false end.

Definition isnanf_invs (m:memory) (x rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x145400 => Some (s R_YMM0 = x /\ s V_MEM64 = m /\ s R_RSP = rsp)
  | 0x145418 => Some (s R_RAX = (if is_nan32 x then 1 else 0) /\ s R_RSP = rsp /\ s V_MEM64 = m)
  | _ => None
  end | _ => None end.

Theorem isnanf_correct:
  forall s t s' x' m x rsp
         (ENTRY: startof t (x',s') = (Addr 0x145400, s))
         (MDL: models x64typctx s)
         (X: s R_YMM0 = x)  (MEM: s V_MEM64 = m) (RSP: s R_RSP = rsp) ,
  satisfies_all isnanf_amd64 (isnanf_invs m x rsp) isnanf_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply isnanf_welltyped. intro MDL1.
  clear - PRE MDL1 . rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [X [MEM RSP]].
  repeat x64_step.
  split; [|split; [assumption | exact MEM]].
  rewrite shr_msub32, nan32_iff. reflexivity.
  change (2^31) with 2147483648. lia. apply N.mod_lt. discriminate.
Qed.
