(* Exact speed encoding update and actual errno-location error call. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_calls i386_deep_stack.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed __errno_location_i386 __errno_location_proof cfsetospeed_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition cfsetospeed_linked:=updateall2 cfsetospeed_i386 __errno_location_i386.
Lemma cfsetospeed_linked_caller:prog_subset cfsetospeed_i386 cfsetospeed_linked.
Proof.
 intros s a insn H;unfold cfsetospeed_linked,updateall2,updateall,cfsetospeed_i386,__errno_location_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma cfsetospeed_linked_errno:prog_subset __errno_location_i386 cfsetospeed_linked.
Proof. intros s a insn H;unfold cfsetospeed_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma cfsetospeed_linked_welltyped:welltyped_prog x86typctx cfsetospeed_linked.
Proof.
 intros s a;unfold cfsetospeed_linked,updateall2,updateall;destruct (__errno_location_i386 s a) as [[sz q]|] eqn:E.
 - pose proof (__errno_location_i386.welltyped s a) as WT;rewrite E in WT;exact WT.
 - apply cfsetospeed_i386.welltyped.
Qed.
Definition cfsetospeed_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x76c96=>Some (s=s0)
 |0x76ca9=>Some (termios_ready s0 s)
 |0x76cbc=>Some (termios_invalid s0 s)
 |0x76cb8=>Some (termios_epilogue false s0 0x76cc1 s)
 |0x76cbb=>Some (termios_post false s0 0x76cc1 s)
 |_=>None end|_=>None end.
Definition cfsetospeed_exit:=at_address 0x76cbb.
Lemma cfsetospeed_initial_segment:forall s0,termios_set_pre s0 ->forall t,
 nextinv cfsetospeed_linked (cfsetospeed_invs s0) cfsetospeed_exit false ((Addr 0x76c96,s0)::t).
Proof.
 intros s0 PRE t;repeat x86_step.
 all: unfold termios_ready,termios_invalid,termios_frame;psimpl.
 all: repeat split;try reflexivity.
 all: unfold termios_speed_valid,termios_speed,binary_arg2;first[apply N.eqb_eq in BC;exact BC|apply N.eqb_neq in BC;exact BC].
Qed.
Lemma cfsetospeed_valid_segment:forall s0 s,termios_ready s0 s ->forall t,
 nextinv cfsetospeed_linked (cfsetospeed_invs s0) cfsetospeed_exit false ((Addr 0x76ca9,s)::t).
Proof.
 intros s0 s [(MEM & SP & BX & SI & DI & BP & RD & WR & GS & DF) [CX [DX VALID]]] t.
 pose proof (proj2 (termios_speed_bad_false s0) VALID) as BAD;repeat x86_step.
 unfold termios_epilogue,termios_frame,termios_endmem,termios_result;rewrite BAD.
 unfold termios_success_memory,termios_output_flags,termios_cflag;psimpl;elimstore;psimpl.
 repeat split;first[reflexivity|assumption].
Qed.
Lemma cfsetospeed_error_segment:forall s0 s,termios_set_pre s0 ->termios_invalid s0 s ->forall t,
 nextinv cfsetospeed_linked (cfsetospeed_invs s0) cfsetospeed_exit false ((Addr 0x76cbc,s)::t).
Proof.
 intros s0 s PRE [(MEM & SP & BX & SI & DI & BP & RD & WR & GS & DF) INVALID] t.
 pose proof (termios_errno_original s0 0x76cc1 PRE INVALID) as READGS.
 pose proof (proj2 (termios_speed_bad_true s0) INVALID) as BAD;repeat x86_step.
 unfold termios_epilogue,termios_frame,termios_endmem,termios_result;rewrite BAD.
 unfold termios_error_memory,termios_error_seed,termios_errno in *;psimpl;elimstore;psimpl.
 rewrite READGS;repeat split;first[reflexivity|assumption].
Qed.
Lemma cfsetospeed_cleanup_segment:forall s0 s,termios_set_pre s0 ->termios_epilogue false s0 0x76cc1 s ->forall t,
 nextinv cfsetospeed_linked (cfsetospeed_invs s0) cfsetospeed_exit false ((Addr 0x76cb8,s)::t).
Proof.
 intros s0 s PRE [(MEM & SP & BX & SI & DI & BP & RD & WR & GS & DF) AX] t.
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND;repeat x86_step.
 unfold termios_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite (N.mod_small _ _ BOUND).
 repeat split;first[reflexivity|assumption].
Qed.
