(* pthread_equal -- compare thread IDs

   SEMANTICS
   ---------
   pthread_equal compares two thread identifiers.  In glibc, pthread_t is an
   unsigned long, so the comparison is 64-bit integer equality.  It returns
   exactly 1 when they are equal and 0 otherwise.

   SPECIFICATION (man 3 pthread_equal, Linux man-pages, Ubuntu 22.04)
   -------------------------------------------------------------

     SYNOPSIS
            #include <pthread.h>
            int pthread_equal(pthread_t t1, pthread_t t2);

     DESCRIPTION
            The pthread_equal() function compares two thread identifiers.

     RETURN VALUE
            If  the  two  thread  IDs  are equal, pthread_equal() returns a nonzero
            value; otherwise, it returns 0.

     ERRORS
            This function always succeeds.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_pthread_equal_proof.v (the glibc 2.35 proof of pthread_equal_amd64)
   by repair/port_proof.py.  Unchanged instructions: 5 of 5 (identical code).
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x1a4f80, 12 -> 0x1a4f8c
   Hand changes: none.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol pthread_equal at Ghidra address 0x1a4f80 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see pthread_equal_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = t1, RSI = t2 (pthread_t = unsigned long, 64 bits).
   Output:  On return, RAX = 1 if t1 = t2, and RAX = 0 otherwise.
   Frame:   RSP is unchanged at the RET, so control returns to the caller's
            return address.  Memory is not modified.  No callee-saved register
            (RBX, RBP, R12-R15) is modified.
 *)

Require Import Picinae_amd64.
Require Import pthread_equal_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Import ListNotations.
Open Scope N.

Theorem pthread_equal_nwc: forall s2 s1, pthread_equal_amd64 s1 = pthread_equal_amd64 s2.
Proof. reflexivity. Qed.

Theorem pthread_equal_welltyped: welltyped_prog x64typctx pthread_equal_amd64.
Proof. Picinae_typecheck. Qed.

Theorem pthread_equal_preserves_memory:
  forall_endstates pthread_equal_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem pthread_equal_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates pthread_equal_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* The RET is at offset 12. *)
Definition pthread_equal_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x1a4f8c => true
  | _ => false
  end | _ => false end.

Definition postcondition (tid1 tid2 rsp:N) (s:store) :=
  s R_RAX = (if tid1 =? tid2 then 1 else 0) /\ s R_RSP = rsp.

Definition pthread_equal_invs (tid1 tid2 rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x1a4f80 => Some (s R_RDI = tid1 /\ s R_RSI = tid2 /\ s R_RSP = rsp)
  | 0x1a4f8c => Some (postcondition tid1 tid2 rsp s)
  | _ => None
  end | _ => None end.

Theorem pthread_equal_correct:
  forall s t s' x' tid1 tid2 rsp
         (ENTRY: startof t (x',s') = (Addr 0x1a4f80,s))
         (MDL: models x64typctx s)
         (T1: s R_RDI = tid1) (T2: s R_RSI = tid2) (RSP: s R_RSP = rsp),
  satisfies_all pthread_equal_amd64 (pthread_equal_invs tid1 tid2 rsp) pthread_equal_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply pthread_equal_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  destruct PRE as [T1 [T2 RSP]].
  repeat x64_step.
  split; [reflexivity|assumption].
Qed.
