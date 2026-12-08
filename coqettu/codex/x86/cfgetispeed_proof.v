(* cfgetispeed -- musl i386, terminal input speed encoding

   SEMANTICS / SPECIFICATION
   Return the encoded input baud-rate bits of the termios c_cflag word.
   Source: local cfgetispeed(3)/cfgetospeed(3), Linux man-pages6.9.1,
   paraphrased. This returns the speed_t encoding rather than a numeric baud rate.
   Exact x86 termios layout: c_cflag at offset8; input uses bits16..31, mask0x100f.

   PROVENANCE
   musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
   SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
   Global entry0x76c5a, RET0x76c67; image base0x10000.
   Frozen Ghidra12.0 strict typed lifter; written by Codex (OpenAI).

   INPUT / OUTPUT
   Termios pointer at entry ESP+4; every flag representation and alignment.
   EAX is the original-memory flag extraction. Preserve memory, stack, all
   callee-saved registers and access permissions; RET pops original RA and adds4.
   Partial correctness in any containing program, no successful-access or
   termination claim and no syscall or caller-provided speed value.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common cfgetispeed_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition cfgetispeed_spec (s0:store):=N.land (getmem 32 LittleE 2 (s0 V_MEM32) (10+cdecl_arg s0)) 4111.
Definition cfgetispeed_invs (s0:store):=leaf_invs 0x76c5a 0x76c67 s0 (cfgetispeed_spec s0).
Definition cfgetispeed_exit:=at_address 0x76c67.
Theorem cfgetispeed_cflag:forall s0,cfgetispeed_spec s0=
  N.land (N.shiftr (getmem 32 LittleE 4 (s0 V_MEM32) (8+cdecl_arg s0)) 16) 4111.
Proof.
  intros s0. unfold cfgetispeed_spec.
  change (N.land (getmem 32 LittleE 2 (s0 V_MEM32) (10+cdecl_arg s0)) 4111=
    N.land (N.shiftr (getmem 32 LittleE 4 (s0 V_MEM32) (8+cdecl_arg s0)) (2*8)) 4111).
  rewrite (shiftr_getmem 32 LittleE 2 4 (s0 V_MEM32) (8+cdecl_arg s0)).
  replace (8+cdecl_arg s0+2) with (10+cdecl_arg s0) by lia. reflexivity.
Qed.
Theorem cfgetispeed_masked:forall s0,N.land (cfgetispeed_spec s0) 4111=cfgetispeed_spec s0.
Proof. intros. unfold cfgetispeed_spec. rewrite <-N.land_assoc,N.land_diag;reflexivity. Qed.
Theorem cfgetispeed_nwc:forall s1 s2,cfgetispeed_i386 s1=cfgetispeed_i386 s2.
Proof. reflexivity. Qed.
Theorem cfgetispeed_preserves_memory:forall_endstates cfgetispeed_i386 (fun _ s _ s'=>s V_MEM32=s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.
Theorem cfgetispeed_preserves_callee_saved:forall v,List.In v cdecl_saved ->
  forall_endstates cfgetispeed_i386 (fun _ s _ s'=>s v=s' v).
Proof. prove_cdecl_saved. Qed.
Theorem cfgetispeed_correct_local:forall s0 t xs (ENTRY:startof t xs=(Addr 0x76c5a,s0)),
  satisfies_all cfgetispeed_i386 (cfgetispeed_invs s0) cfgetispeed_exit (xs::t).
Proof.
  intros s0 t xs ENTRY. apply prove_invs.
  - simpl. rewrite ENTRY. x86_step. reflexivity.
  - intros t1 a s t2 UT SPL PRE. clear -PRE. unfold cfgetispeed_invs,leaf_invs in PRE.
    destruct_inv 32 PRE.
    all: try subst s.
    all: unfold cfgetispeed_invs,leaf_invs,cfgetispeed_exit,at_address.
    all: repeat x86_step.
    all: try exact PRE.
    all: unfold cdecl_leaf_post,cdecl_leaf_frame,cfgetispeed_spec.
    all: psimpl.
    all: repeat split;try reflexivity.
    all: replace (cdecl_arg s0+10) with (10+cdecl_arg s0) by lia.
    all: reflexivity.
Qed.
Theorem cfgetispeed_correct:forall prog (EXT:prog_subset cfgetispeed_i386 prog) s0 t xs
  (ENTRY:startof t xs=(Addr 0x76c5a,s0)),satisfies_all prog (cfgetispeed_invs s0) cfgetispeed_exit (xs::t).
Proof.
  intros prog EXT s0 t xs ENTRY. eapply leaf_correct_extend with (p:=cfgetispeed_i386).
  - exact EXT.
  - intros s H;discriminate H.
  - intros s H;discriminate H.
  - intros;apply cfgetispeed_correct_local;assumption.
  - exact ENTRY.
Qed.
Theorem cfgetispeed_returns:forall prog (EXT:prog_subset cfgetispeed_i386 prog) s0 t s x s'
  (ENTRY:startof t (Addr 0x76c67,s)=(Addr 0x76c5a,s0))
  (XP:exec_prog prog ((x,s')::(Addr 0x76c67,s)::t)) (UT:unterminated cfgetispeed_exit t),
  cdecl_returned s0 (cfgetispeed_spec s0) x s'.
Proof.
  intros prog EXT s0 t s x s' ENTRY XP UT.
  eapply leaf_return with (p:=prog) (t:=t) (s:=s) (entry:=0x76c5a) (ret:=0x76c67).
  - discriminate.
  - apply EXT;reflexivity.
  - apply cfgetispeed_correct;assumption.
  - exact XP.
  - exact UT.
Qed.
