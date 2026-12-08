(* Both-speed actual entry/PIC, first call and success/error branch. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_unary_call i386_binary_call i386_calls pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed cfsetspeed_memory cfsetspeed_i386 cfsetspeed_support cfsetspeed_output_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma cfsetspeed_entry_segment:forall s0 t,
 nextinv cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit false ((Addr 0x76d09,s0)::t).
Proof.
 intros;repeat x86_step;unfold unary_frame,cfsetspeed_m1,unary_m1,save_ebx_memory;psimpl;repeat split;reflexivity.
Qed.
Lemma cfsetspeed_pic_segment:forall s0 s,unary_frame s0 (cfsetspeed_m1 s0) 4 s ->s R_GS_BASE=s0 R_GS_BASE ->s R_DF=s0 R_DF ->forall t,
 nextinv cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit false ((Addr 0x76d0a,s)::t).
Proof.
 intros s0 s (MEM & SP & SI & DI & BP & RD & WR) GS DF t;repeat x86_step.
 unfold unary_frame,cfsetspeed_m2,unary_m2,unary_m1;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma cfsetspeed_setup_segment:forall s0 s,unary_frame s0 (cfsetspeed_m2 s0) 4 s ->s R_GS_BASE=s0 R_GS_BASE ->s R_DF=s0 R_DF ->s R_EBX=0x76d0f ->forall t,
 nextinv cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit false ((Addr 0x76d0f,s)::t).
Proof.
 intros s0 s (MEM & SP & SI & DI & BP & RD & WR) GS DF BX t;repeat x86_step.
 unfold unary_frame,cfsetspeed_m4,cfsetspeed_m3,cfsetspeed_m2,cfsetspeed_got in *;psimpl;elimstore;psimpl.
 rewrite !unary_m2_stack by (clear;lia);unfold termios_speed,binary_arg2,cdecl_arg;repeat split;first[reflexivity|assumption].
Qed.
Lemma cfsetspeed_first_call_segment:forall s0 s,cfsetspeed_pre s0 ->models x86typctx s ->unary_frame s0 (cfsetspeed_m4 s0) 44 s ->s R_GS_BASE=s0 R_GS_BASE ->s R_DF=s0 R_DF ->s R_EBX=cfsetspeed_got ->forall t,
 nextinv cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit false ((Addr 0x76d20,s)::t).
Proof.
 intros s0 s PRE MDL F GS DF BX t;ISA_invseek.
 eapply models_after_steps with (t1:=nil);[exact MDL|apply cfsetspeed_linked_welltyped|];intro CMDL.
 apply cfsetspeed_output_call;[exact PRE|exact CMDL| | | |].
 - unfold unary_frame in *;destruct F as (MEM & SP & SI & DI & BP & RD & WR);unfold cfsetspeed_m5;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
 - psimpl;exact BX.
 - psimpl;exact GS.
 - psimpl;exact DF.
Qed.
Lemma cfsetspeed_first_branch_segment:forall s0 s,cfsetspeed_first_result s0 s ->forall t,
 nextinv cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit false ((Addr 0x76d25,s)::t).
Proof.
 intros s0 s [(MEM & SP & SI & DI & BP & RD & WR) [BX [DF AX]]] t.
 unfold termios_result in AX;destruct (termios_speed_bad s0) eqn:BAD;repeat x86_step.
 - unfold cfsetspeed_cleanup,unary_frame,cfsetspeed_memory,termios_result;rewrite BAD;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
 - apply termios_speed_bad_false in BAD;unfold cfsetspeed_before_second,unary_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
