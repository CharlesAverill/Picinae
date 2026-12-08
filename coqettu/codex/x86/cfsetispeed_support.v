(* Exact speed encoding update and actual errno-location error call. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_calls i386_deep_stack.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed __errno_location_i386 __errno_location_proof cfsetispeed_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition cfsetispeed_linked:=updateall2 cfsetispeed_i386 __errno_location_i386.
Lemma cfsetispeed_linked_caller:prog_subset cfsetispeed_i386 cfsetispeed_linked.
Proof.
 intros s a insn H;unfold cfsetispeed_linked,updateall2,updateall,cfsetispeed_i386,__errno_location_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma cfsetispeed_linked_errno:prog_subset __errno_location_i386 cfsetispeed_linked.
Proof. intros s a insn H;unfold cfsetispeed_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma cfsetispeed_linked_welltyped:welltyped_prog x86typctx cfsetispeed_linked.
Proof.
 intros s a;unfold cfsetispeed_linked,updateall2,updateall;destruct (__errno_location_i386 s a) as [[sz q]|] eqn:E.
 - pose proof (__errno_location_i386.welltyped s a) as WT;rewrite E in WT;exact WT.
 - apply cfsetispeed_i386.welltyped.
Qed.
Definition cfsetispeed_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x76cce=>Some (s=s0)
 |0x76ce1=>Some (termios_ready s0 s)
 |0x76cf7=>Some (termios_invalid s0 s)
 |0x76cf3=>Some (termios_epilogue true s0 0x76cfc s)
 |0x76cf6=>Some (termios_post true s0 0x76cfc s)
 |_=>None end|_=>None end.
Definition cfsetispeed_exit:=at_address 0x76cf6.
Lemma cfsetispeed_initial_segment:forall s0,termios_set_pre s0 ->forall t,
 nextinv cfsetispeed_linked (cfsetispeed_invs s0) cfsetispeed_exit false ((Addr 0x76cce,s0)::t).
Proof.
 intros s0 PRE t;repeat x86_step.
 all: unfold termios_ready,termios_invalid,termios_frame;psimpl.
 all: repeat split;try reflexivity.
 all: unfold termios_speed_valid,termios_speed,binary_arg2;first[apply N.eqb_eq in BC;exact BC|apply N.eqb_neq in BC;exact BC].
Qed.
Lemma cfsetispeed_valid_segment:forall s0 s,termios_ready s0 s ->forall t,
 nextinv cfsetispeed_linked (cfsetispeed_invs s0) cfsetispeed_exit false ((Addr 0x76ce1,s)::t).
Proof.
 intros s0 s [(MEM & SP & BX & SI & DI & BP & RD & WR & GS & DF) [CX [DX VALID]]] t.
 pose proof (proj2 (termios_speed_bad_false s0) VALID) as BAD;repeat x86_step.
 unfold termios_epilogue,termios_frame,termios_endmem,termios_result;rewrite BAD.
 unfold termios_success_memory,termios_input_flags,termios_cflag;psimpl;elimstore;psimpl.
 repeat split;first[reflexivity|assumption].
Qed.
Lemma cfsetispeed_error_segment:forall s0 s,termios_set_pre s0 ->termios_invalid s0 s ->forall t,
 nextinv cfsetispeed_linked (cfsetispeed_invs s0) cfsetispeed_exit false ((Addr 0x76cf7,s)::t).
Proof.
 intros s0 s PRE [(MEM & SP & BX & SI & DI & BP & RD & WR & GS & DF) INVALID] t.
 pose proof (termios_errno_original s0 0x76cfc PRE INVALID) as READGS.
 pose proof (proj2 (termios_speed_bad_true s0) INVALID) as BAD;repeat x86_step.
 unfold termios_epilogue,termios_frame,termios_endmem,termios_result;rewrite BAD.
 unfold termios_error_memory,termios_error_seed,termios_errno in *;psimpl;elimstore;psimpl.
 rewrite READGS;repeat split;first[reflexivity|assumption].
Qed.
Lemma cfsetispeed_cleanup_segment:forall s0 s,termios_set_pre s0 ->termios_epilogue true s0 0x76cfc s ->forall t,
 nextinv cfsetispeed_linked (cfsetispeed_invs s0) cfsetispeed_exit false ((Addr 0x76cf3,s)::t).
Proof.
 intros s0 s PRE [(MEM & SP & BX & SI & DI & BP & RD & WR & GS & DF) AX] t.
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND;repeat x86_step.
 unfold termios_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite (N.mod_small _ _ BOUND).
 repeat split;first[reflexivity|assumption].
Qed.
