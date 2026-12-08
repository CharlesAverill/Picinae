(* ns_get16 -- musl i386, unsigned network-order 16-bit decoding

   SEMANTICS / SPECIFICATION
   Read two octets in network byte order and return their unsigned value.
   Source: local resolver(3) manual; the exported decoder's exact width and
   order follow the ELF instructions. No input value or alignment restriction.

   PROVENANCE
   musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
   SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
   ELF0x59acd/global0x69acd, RET0x69adb; Ghidra image base0x10000.
   Frozen Ghidra12.0 strict typed lifter; written by Codex (OpenAI).

   INPUT / OUTPUT
   Pointer at entry ESP+4. EAX is the unsigned big-endian two-byte read from
   original memory, in [0,65535]. Preserve memory, stack, saved registers and
   access permissions; RET pops the original RA and adds four to ESP.
   Partial correctness in any containing program, without an access-success
   or termination assertion. No caller-supplied decoded value.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_network ns_get16_i386.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Definition ns_get16_spec (s0:store):=getmem 32 BigE 2 (s0 V_MEM32) (cdecl_arg s0).
Definition ns_get16_invs (s0:store):=leaf_invs 0x69acd 0x69adb s0 (ns_get16_spec s0).
Definition ns_get16_exit:=at_address 0x69adb.
Theorem ns_get16_range:forall s0,ns_get16_spec s0<65536.
Proof. intros. apply getmem_bound. Qed.
Theorem ns_get16_nwc:forall s1 s2,ns_get16_i386 s1=ns_get16_i386 s2.
Proof. reflexivity. Qed.
Theorem ns_get16_preserves_memory:forall_endstates ns_get16_i386 (fun _ s _ s'=>s V_MEM32=s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.
Theorem ns_get16_preserves_callee_saved:forall v,List.In v cdecl_saved ->
  forall_endstates ns_get16_i386 (fun _ s _ s'=>s v=s' v).
Proof. prove_cdecl_saved. Qed.
Theorem ns_get16_correct_local:forall s0 t xs (ENTRY:startof t xs=(Addr 0x69acd,s0)),
  satisfies_all ns_get16_i386 (ns_get16_invs s0) ns_get16_exit (xs::t).
Proof.
  intros s0 t xs ENTRY. apply prove_invs.
  - simpl. rewrite ENTRY. x86_step. reflexivity.
  - intros t1 a s t2 UT SPL PRE. clear -PRE. unfold ns_get16_invs,leaf_invs in PRE.
    destruct_inv 32 PRE.
    all: try subst s.
    all: unfold ns_get16_invs,leaf_invs,ns_get16_exit,at_address.
    all: repeat x86_step.
    all: try exact PRE.
    all: unfold cdecl_leaf_post,cdecl_leaf_frame,ns_get16_spec,cdecl_arg.
    all: psimpl.
    all: repeat split;try reflexivity.
    all: apply network_load16.
Qed.
Theorem ns_get16_correct:forall prog (EXT:prog_subset ns_get16_i386 prog) s0 t xs
  (ENTRY:startof t xs=(Addr 0x69acd,s0)),satisfies_all prog (ns_get16_invs s0) ns_get16_exit (xs::t).
Proof.
  intros prog EXT s0 t xs ENTRY. eapply leaf_correct_extend with (p:=ns_get16_i386).
  - exact EXT.
  - intros s H;discriminate H.
  - intros s H;discriminate H.
  - intros;apply ns_get16_correct_local;assumption.
  - exact ENTRY.
Qed.
Theorem ns_get16_returns:forall prog (EXT:prog_subset ns_get16_i386 prog) s0 t s x s'
  (ENTRY:startof t (Addr 0x69adb,s)=(Addr 0x69acd,s0))
  (XP:exec_prog prog ((x,s')::(Addr 0x69adb,s)::t)) (UT:unterminated ns_get16_exit t),
  cdecl_returned s0 (ns_get16_spec s0) x s'.
Proof.
  intros prog EXT s0 t s x s' ENTRY XP UT.
  eapply leaf_return with (p:=prog) (t:=t) (s:=s) (entry:=0x69acd) (ret:=0x69adb).
  - discriminate.
  - apply EXT;reflexivity.
  - apply ns_get16_correct;assumption.
  - exact XP.
  - exact UT.
Qed.
