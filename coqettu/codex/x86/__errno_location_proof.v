(* __errno_location -- musl i386 thread-local errno address

 SPECIFICATION
 int *__errno_location(void); Return the current thread's errno cell address.
 In this assigned i386 ELF: load the32-bit thread pointer through GS:0 and add28.
 Source: local errno(3), Linux man-pages6.9.1 (paraphrased); offset from ELF.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x4062d/global0x5062d,RET0x50636,image base0x10000,3 instructions.
 Pinned Codex Ghidra12.0 strict lifter and reviewed32-bit GS-base name adapter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 No argument, arbitrary GS base and original thread-pointer word. EAX returns
 (original GS:0 word+28) modulo2^32. No assumed thread-layout value, pointer bound,
 length or precomputed errno pointer. Memory and complete cdecl ABI frame survive;
 RET pops the original address. Partial correctness in any containing program.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common.
From Picinae.coqettu.codex.x86 Require Import __errno_location_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition errno_location_spec (s0:store):=(getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_GS_BASE)+28) mod 2^32.
Definition __errno_location_invs s0:=leaf_invs 0x5062d 0x50636 s0 (errno_location_spec s0).
Definition __errno_location_exit:=at_address 0x50636.
Theorem __errno_location_nwc:forall s1 s2,__errno_location_i386 s1=__errno_location_i386 s2.
Proof. reflexivity. Qed.
Theorem __errno_location_preserves_memory:forall_endstates __errno_location_i386 (fun _ s _ s'=>s V_MEM32=s' V_MEM32).
Proof. apply noassign_prog_same;prove_noassign. Qed.
Theorem __errno_location_preserves_callee_saved:forall v,List.In v cdecl_saved ->forall_endstates __errno_location_i386 (fun _ s _ s'=>s v=s' v).
Proof. prove_cdecl_saved. Qed.
Theorem __errno_location_preserves_gs_base:forall_endstates __errno_location_i386 (fun _ s _ s'=>s R_GS_BASE=s' R_GS_BASE).
Proof. apply noassign_prog_same;prove_noassign. Qed.
Theorem __errno_location_preserves_df:forall_endstates __errno_location_i386 (fun _ s _ s'=>s R_DF=s' R_DF).
Proof. apply noassign_prog_same;prove_noassign. Qed.
Theorem __errno_location_correct_local:forall s0 t xs (ENTRY:startof t xs=(Addr 0x5062d,s0)),
 satisfies_all __errno_location_i386 (__errno_location_invs s0) __errno_location_exit (xs::t).
Proof.
 intros s0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE;unfold __errno_location_invs,leaf_invs in PRE;destruct_inv 32 PRE.
   all: try subst s.
   all: unfold __errno_location_invs,leaf_invs,__errno_location_exit,at_address;repeat x86_step.
   all: try exact PRE.
   all: unfold cdecl_leaf_post,cdecl_leaf_frame,errno_location_spec;psimpl;repeat split;reflexivity.
Qed.
Theorem __errno_location_correct:forall prog (EXT:prog_subset __errno_location_i386 prog) s0 t xs
 (ENTRY:startof t xs=(Addr 0x5062d,s0)),satisfies_all prog (__errno_location_invs s0) __errno_location_exit (xs::t).
Proof.
 intros prog EXT s0 t xs ENTRY;eapply leaf_correct_extend with (p:=__errno_location_i386).
 - exact EXT.
 - intros s H;discriminate H.
 - intros s H;discriminate H.
 - intros;apply __errno_location_correct_local;assumption.
 - exact ENTRY.
Qed.
Theorem __errno_location_returns:forall prog (EXT:prog_subset __errno_location_i386 prog) s0 t s x s'
 (ENTRY:startof t (Addr 0x50636,s)=(Addr 0x5062d,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x50636,s)::t)) (UT:unterminated __errno_location_exit t),
 cdecl_returned s0 (errno_location_spec s0) x s'.
Proof.
 intros prog EXT s0 t s x s' ENTRY XP UT;eapply leaf_return with (p:=prog) (t:=t) (s:=s) (entry:=0x5062d) (ret:=0x50636).
 - discriminate.
 - apply EXT;reflexivity.
 - apply __errno_location_correct;assumption.
 - exact XP.
 - exact UT.
Qed.
