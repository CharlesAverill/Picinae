(* Second call setup/return, saved-result reload, ABI restore and original RA. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_unary_call i386_binary_call i386_calls.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed cfsetspeed_memory cfsetspeed_second_memory cfsetspeed_i386 cfsetspeed_support cfsetspeed_input_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma cfsetspeed_saved_bx:forall s0,cfsetspeed_pre s0 ->getmem 32 LittleE 4 (cfsetspeed_memory s0) (msub 32 (s0 R_ESP) 4)=s0 R_EBX.
Proof.
 intros s0 PRE;unfold cfsetspeed_memory;destruct (termios_speed_bad s0) eqn:BAD.
 - rewrite (cfsetspeed_first_saved s0 4 PRE ltac:(clear;lia));unfold cfsetspeed_m5,cfsetspeed_m4,cfsetspeed_m3,cfsetspeed_m2,unary_m2,unary_m1.
   rewrite !deep_saved_word_frame by (clear;lia);apply saved_ebx_load;apply (proj1 PRE);reflexivity.
 - apply cfsetspeed_second_saved;[exact PRE|apply termios_speed_bad_false;exact BAD].
Qed.
Lemma cfsetspeed_return_address:forall s0,cfsetspeed_pre s0 ->getmem 32 LittleE 4 (cfsetspeed_memory s0) (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
 intros s0 PRE;unfold cfsetspeed_memory;destruct (termios_speed_bad s0) eqn:BAD.
 - pose proof (cfsetspeed_first_above s0 0 PRE ltac:(clear;lia)) as R;rewrite N.add_0_l in R;exact R.
 - apply termios_speed_bad_false in BAD;pose proof (cfsetspeed_second_above s0 0 PRE BAD ltac:(clear;lia)) as R;rewrite N.add_0_l in R;exact R.
Qed.
Lemma cfsetspeed_second_setup_arg:forall s0,cfsetspeed_pre s0 ->
 getmem 32 LittleE 4 (setmem 32 LittleE 4 (setmem 32 LittleE 4 (cfsetspeed_first_memory s0) (msub 32 (s0 R_ESP) 16) 0) (msub 32 (s0 R_ESP) 40) 0) (4+s0 R_ESP)=cdecl_arg s0.
Proof.
 intros s0 PRE;rewrite (N.add_comm 4 (s0 R_ESP)),!deep_stack_word_frame by (clear;lia);rewrite N.add_comm,(cfsetspeed_first_above s0 4 PRE ltac:(clear;lia));reflexivity.
Qed.
Lemma cfsetspeed_second_setup_segment:forall s0 s,cfsetspeed_pre s0 ->cfsetspeed_before_second s0 s ->forall t,
 nextinv cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit false ((Addr 0x76d35,s)::t).
Proof.
 intros s0 s PRE [(MEM & SP & SI & DI & BP & RD & WR) [BX [DF [AX [DX VALID]]]]] t;repeat x86_step.
 unfold unary_frame,cfsetspeed_m7,cfsetspeed_m6;psimpl;elimstore;psimpl;rewrite (cfsetspeed_first_above s0 4 PRE ltac:(clear;lia));fold (cdecl_arg s0).
 repeat split;first[reflexivity|assumption].
Qed.
Lemma cfsetspeed_second_call_segment:forall s0 s,cfsetspeed_pre s0 ->models x86typctx s ->unary_frame s0 (cfsetspeed_m7 s0) 44 s ->s R_DF=s0 R_DF ->s R_EBX=cfsetspeed_got ->termios_speed_valid s0 ->forall t,
 nextinv cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit false ((Addr 0x76d42,s)::t).
Proof.
 intros s0 s PRE MDL F DF BX VALID t;ISA_invseek.
 eapply models_after_steps with (t1:=nil);[exact MDL|apply cfsetspeed_linked_welltyped|];intro CMDL.
 apply cfsetspeed_input_call;[exact PRE|exact VALID|exact CMDL| | |].
 - unfold unary_frame in *;destruct F as (MEM & SP & SI & DI & BP & RD & WR);unfold cfsetspeed_m8;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
 - psimpl;exact BX.
 - psimpl;exact DF.
Qed.
Lemma cfsetspeed_second_return_segment:forall s0 s,cfsetspeed_pre s0 ->cfsetspeed_second_result s0 s ->forall t,
 nextinv cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit false ((Addr 0x76d47,s)::t).
Proof.
 intros s0 s PRE [(MEM & SP & SI & DI & BP & RD & WR) [BX [DF VALID]]] t.
 pose proof (proj2 (termios_speed_bad_false s0) VALID) as BAD.
 pose proof (cfsetspeed_second_local s0 PRE VALID) as LOCAL;repeat x86_step.
 unfold cfsetspeed_cleanup,unary_frame,cfsetspeed_memory,termios_result;rewrite BAD;psimpl;elimstore;psimpl;rewrite LOCAL.
 repeat split;first[reflexivity|assumption].
Qed.
Lemma cfsetspeed_restore_segment:forall s0 s,cfsetspeed_pre s0 ->cfsetspeed_cleanup s0 s ->forall t,
 nextinv cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit false ((Addr 0x76d2e,s)::t).
Proof.
 intros s0 s PRE [(MEM & SP & SI & DI & BP & RD & WR) [DF DX]] t.
 pose proof (cfsetspeed_saved_bx s0 PRE) as SAV;pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND;repeat x86_step.
 unfold cfsetspeed_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite SAV,(N.mod_small _ _ BOUND).
 repeat split;first[reflexivity|assumption].
Qed.
