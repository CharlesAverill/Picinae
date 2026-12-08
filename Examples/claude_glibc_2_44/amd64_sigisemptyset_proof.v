(* sigisemptyset -- test whether a signal set is empty

   SEMANTICS
   ---------
   sigisemptyset reports whether a signal set contains no signals.  glibc
   represents signal n (1 <= n <= 64) as bit n-1 of the first 64-bit word of
   sigset_t; sigismember, sigaddset and sigdelset use this representation.

   glibc 2.35 tested only the low 4 bytes of that word (it computed the
   result through an int), so a set of signals 33..64 such as {SIGRTMIN}
   was reported as empty.  glibc 2.44 compares the whole 64-bit word with 0
   (CMP qword ptr [RDI],0), which fixes that bug: sigisemptyset_meets_spec
   below proves the result is 1 exactly for the empty set.

   SPECIFICATION (man 3 sigsetops, Linux man-pages, Ubuntu 22.04)
   -------------------------------------------------------------

     SYNOPSIS
            #include <signal.h>
            int sigisemptyset(const sigset_t *set);

     DESCRIPTION
        Glibc extensions
            If  the  _GNU_SOURCE feature test macro is defined, then <signal.h> ex-
            poses three other functions for manipulating signal sets:

            int sigisemptyset(const sigset_t *set);
            [...]
            sigisemptyset() returns 1 if set contains no signals, and 0 otherwise.

     (sigsetops(3) also says these functions set errno on error; glibc's
      sigisemptyset returns -1 with errno = EINVAL when set is NULL.)

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_sigisemptyset_proof.v (the glibc 2.35 proof of sigisemptyset_amd64)
   by repair/port_proof.py.  Unchanged instructions: 10 of 12.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x1467f0, 18 -> 0x146802, 43 -> 0x14681b
   Moved data / external addresses (from aligned instructions):
     0x319e10 -> 0x317de8
   Hand changes: the 2.35 code tested the dword at set (MOV EDX,[RDI];
     TEST EDX,EDX); 2.44 tests the qword (CMP qword ptr [RDI],0).
     * postcondition: RAX = (if m Ⓠ[set] =? 0 then 1 else 0) instead of
       m Ⓓ[set].
     * proof tail: `rewrite setmem_mod_l` became `try rewrite setmem_mod_l`
       (the 2.44 errno address fs + m Ⓠ[errno_slot] carries no mod).
     * the 2.35 bug theorems (low_word, sigisemptyset_ignores_rt_signals,
       sigisemptyset_rtmin_counterexample, sigisemptyset_sound_low) no longer
       describe the code; they are replaced by sigisemptyset_meets_spec (the
       result is 1 iff the set is empty, all 64 signals).
     * SEMANTICS and Output/Spec text updated.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol sigisemptyset at Ghidra address 0x1467f0 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see sigisemptyset_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = set; m = memory on entry; fs = FS_BASE (thread pointer).
   Output:  If set <> NULL: RAX = 1 if the 64-bit word m[set] is 0, else RAX = 0,
              and memory is unchanged.
            If set = NULL: RAX = 0xffffffff (int -1), and the only memory change
              is errno = EINVAL (22): the 4-byte store at fs + m[GOT], where
              GOT = 0x317de8 is the GOT slot holding errno's TLS offset.
   Model:   The GOT slot is a rip-relative reference, so Ghidra resolved it to an
            absolute address for libc loaded at its image base 0x100000.
   Spec:    sigisemptyset_meets_spec: for set <> NULL the result is 1 iff
            no signal 1..64 is a member, as the man page says.
   Frame:   RSP is unchanged at both RETs, so control returns to the caller's
            return address.  No callee-saved register (RBX, RBP, R12-R15) is
            modified.
 *)

Require Import Picinae_amd64.
Require Import sigisemptyset_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Import ListNotations.
Open Scope N.

Theorem sigisemptyset_nwc: forall s2 s1, sigisemptyset_amd64 s1 = sigisemptyset_amd64 s2.
Proof. reflexivity. Qed.

Theorem sigisemptyset_welltyped: welltyped_prog x64typctx sigisemptyset_amd64.
Proof. Picinae_typecheck. Qed.

Theorem sigisemptyset_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates sigisemptyset_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* The RET instructions are at offsets 18 and 43. *)
Definition sigisemptyset_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x146802 | 0x14681b => true
  | _ => false
  end | _ => false end.

(* glibc's membership: signal n (1..64) is bit n-1 of the first word. *)
Definition sig_member (m:memory) (set n:N) := N.testbit (m Ⓠ[set]) (n - 1).
Definition sig_empty (m:memory) (set:N) := forall n, 1 <= n <= 64 -> sig_member m set n = false.

Definition errno_slot := 0x317de8.

Definition postcondition (m set fs rsp:N) (s:store) :=
  s R_RSP = rsp /\
  if set =? 0 then s R_RAX = 0xffffffff /\ s V_MEM64 = m [Ⓓ fs ⊕ m Ⓠ[errno_slot] := 22]
  else s R_RAX = (if m Ⓠ[set] =? 0 then 1 else 0) /\ s V_MEM64 = m.

Definition sigisemptyset_invs (m set fs rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x1467f0 => Some (s V_MEM64 = m /\ s R_RDI = set /\ s R_FS_BASE = fs /\ s R_RSP = rsp)
  | 0x146802 | 0x14681b => Some (postcondition m set fs rsp s)
  | _ => None
  end | _ => None end.

Theorem sigisemptyset_correct:
  forall s t s' x' m set fs rsp
         (ENTRY: startof t (x',s') = (Addr 0x1467f0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (SET: s R_RDI = set) (FS: s R_FS_BASE = fs)
         (RSP: s R_RSP = rsp),
  satisfies_all sigisemptyset_amd64 (sigisemptyset_invs m set fs rsp)
                sigisemptyset_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply sigisemptyset_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  destruct PRE as [MEM [SET [FS RSP]]].
  repeat x64_step.
  all: split; [assumption|]; rewrite BC; split;
       try reflexivity; unfold errno_slot; try rewrite setmem_mod_l; reflexivity.
Qed.

(* The 8-byte test sees exactly signals 1..64: the result is 1 iff the set is empty. *)
Theorem sigisemptyset_meets_spec:
  forall m set, (if m Ⓠ[set] =? 0 then 1 else 0) = 1 <-> sig_empty m set.
Proof.
  intros m set. split.
  - intros R n N. unfold sig_member.
    destruct (N.eqb_spec (m Ⓠ[set]) 0) as [Z|Z]; [|discriminate R].
    rewrite Z. apply N.bits_0.
  - intro E. replace (m Ⓠ[set]) with 0. reflexivity.
    symmetry. apply N.bits_inj_0. intro i.
    destruct (N.ltb_spec i 64).
      specialize (E (i+1)). unfold sig_member in E. rewrite N.add_sub in E. apply E. lia.
      apply (bound_hibits_zero 64). apply (getmem_bound 64 LittleE 8). assumption.
Qed.
