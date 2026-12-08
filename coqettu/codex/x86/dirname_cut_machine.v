(* Abstract-memory machine segment for dirname's final byte store. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_strings.
From Picinae.coqettu.codex.x86 Require Import dirname_i386 dirname_memory dirname_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma dirname_cut_machine_segment:forall s0 s p c m,
 s V_MEM32=m ->dirname_regs s0 12 s ->s R_EDX=p ->s R_EAX=c ->
 dirname_result s0 p (setmem 32 LittleE 1 m (1+p+c) 0) ->
 getmem 32 LittleE 4 (setmem 32 LittleE 1 m (1+p+c) 0) (msub 32 (s0 R_ESP) 4)=s0 R_EBX ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46875,s)::t).
Proof.
 intros s0 s p c m MEM (SP & BX & SI & DI & BP & RD & WR & DF) DX AX RESULT SAVED t.
 repeat x86_step;unfold dirname_restore;exists p;psimpl;elimstore;psimpl;rewrite ?MEM.
 split;[exact RESULT|];split;[exact SAVED|];unfold dirname_regs;repeat split;first[reflexivity|assumption].
Qed.
