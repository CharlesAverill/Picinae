(* isxdigit -- musl i386

   SEMANTICS
   ---------
   Classify the full 32-bit argument as an ASCII hexadecimal digit.
   Return exactly zero or one, preserving memory and the cdecl ABI frame.

   SPECIFICATION (isxdigit(3), Linux man-pages 6.9.1, 2024-06-15)
   -------------------------------------------------------
     #include <ctype.h>
     int isxdigit(int c);
   Return nonzero exactly for an ASCII hexadecimal digit; musl returns one.
   Source: /usr/share/man/man3/isalpha.3.gz (paraphrased).

   PROVENANCE
   ----------
   Binary: coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1, musl-1.2.6-r6
   SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
   Symbol: isxdigit, ELF VA 0x3f5ee; global entry 0x4f5ee, RET 0x4f60f.
   Lifter: Ghidra 12.0 PUBLIC, pinned ../lifter_base and Codex-local wrapper;
           strict global lift with generated type check.
   Model: Written by Codex (OpenAI); checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V i386 cdecl ABI)
   --------------------------------------------------
   Input:  The 32-bit argument is the word at entry ESP+4.
   Output: EAX is the classification result; memory, ESP, callee-saved registers
           and access permissions are preserved. RET pops the original address.
   Scope:  Partial correctness for all binary argument representations, stronger
           than C's unsigned-char/EOF domain. No locale table is consulted.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_bits i386_ascii isxdigit_i386.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.

Definition isxdigit_spec (c:N) : N := if ascii_digit c || ascii_hex_letter c then 1 else 0.
Definition isxdigit_invs (s0 : store) :=
  leaf_invs 0x4f5ee 0x4f60f s0 (isxdigit_spec (cdecl_arg s0)).
Definition isxdigit_exit := at_address 0x4f60f.

Theorem isxdigit_nwc : forall s1 s2, isxdigit_i386 s1 = isxdigit_i386 s2.
Proof. reflexivity. Qed.

Theorem isxdigit_preserves_memory :
  forall_endstates isxdigit_i386 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem isxdigit_correct_local :
  forall s0 t xs (ENTRY : startof t xs = (Addr 0x4f5ee, s0)),
  satisfies_all isxdigit_i386 (isxdigit_invs s0) isxdigit_exit (xs :: t).
Proof.
  intros s0 t xs ENTRY. apply prove_invs.
  - simpl. rewrite ENTRY. x86_step. reflexivity.
  - intros t1 a s t2 UT SPL PRE.
    clear - PRE. unfold isxdigit_invs, leaf_invs in PRE.
    destruct_inv 32 PRE.
    all: try subst s.
    all: unfold isxdigit_invs, leaf_invs, isxdigit_exit, at_address.
    all: repeat x86_step.
    all: unfold cdecl_leaf_post, cdecl_leaf_frame, isxdigit_spec, cdecl_arg.
    all: psimpl.
    all: try exact PRE.
    all: repeat split; try reflexivity.
    all: fold (cdecl_arg s0) in *.
    all: rewrite (ascii_digit_test (cdecl_arg s0)
      ltac:(unfold cdecl_arg; apply getmem_bound)) in BC.
    all: destruct (ascii_digit (cdecl_arg s0)) eqn:DIGIT; cbn in BC; try discriminate.
    all: cbn [orb].
    all: first [reflexivity|apply ascii_hex_letter_test; unfold cdecl_arg; apply getmem_bound].
Qed.

Theorem isxdigit_correct :
  forall prog (EXT : prog_subset isxdigit_i386 prog) s0 t xs
    (ENTRY : startof t xs = (Addr 0x4f5ee, s0)),
  satisfies_all prog (isxdigit_invs s0) isxdigit_exit (xs :: t).
Proof.
  intros prog EXT s0 t xs ENTRY.
  eapply leaf_correct_extend with (p := isxdigit_i386).
  - exact EXT.
  - intros s H. discriminate H.
  - intros s H. discriminate H.
  - intros. apply isxdigit_correct_local. assumption.
  - exact ENTRY.
Qed.

Theorem isxdigit_preserves_callee_saved : forall v,
  List.In v cdecl_saved ->
  forall_endstates isxdigit_i386 (fun _ s _ s' => s v = s' v).
Proof. prove_cdecl_saved. Qed.

Theorem isxdigit_returns :
  forall prog (EXT : prog_subset isxdigit_i386 prog) s0 t s x s'
    (ENTRY : startof t (Addr 0x4f60f,s) = (Addr 0x4f5ee,s0))
    (XP : exec_prog prog ((x,s')::(Addr 0x4f60f,s)::t))
    (UT : unterminated isxdigit_exit t),
  cdecl_returned s0 (isxdigit_spec (cdecl_arg s0)) x s'.
Proof.
  intros prog EXT s0 t s x s' ENTRY XP UT.
  eapply leaf_return with (p := prog) (t := t) (s := s) (entry := 0x4f5ee) (ret := 0x4f60f).
  - discriminate.
  - apply EXT. reflexivity.
  - apply isxdigit_correct; assumption.
  - exact XP.
  - exact UT.
Qed.
