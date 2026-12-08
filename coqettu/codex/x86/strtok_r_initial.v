(* Actual entry/PIC, original save-pointer read and first copied arguments. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_binary_call i386_calls i386_span_outer.

From Picinae.coqettu.codex.x86 Require Import strtok_r_i386 strtok_r_memory strtok_r_result strtok_r_support strtok_r_accept_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strtok_r_entry_segment:forall s0 t,nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit false ((Addr 0x764ae,s0)::t).
Proof. intros;repeat x86_step;unfold strtok_r_initial,strtok_r_m2,strtok_r_m1;psimpl;repeat split;reflexivity. Qed.
Lemma strtok_r_pic_segment:forall s0 s,strtok_r_initial s0 (strtok_r_m2 s0) 8 s ->forall t,
 nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit false ((Addr 0x764b0,s)::t).
Proof.
 intros s0 s (MEM & SP & SI & DI & BP & RD & WR & DF) t;repeat x86_step;unfold strtok_r_initial,strtok_r_m3;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma strtok_r_setup_segment:forall s0 s,strtok_r_pre s0 ->strtok_r_initial s0 (strtok_r_m3 s0) 8 s ->s R_EBX=0x764b5 ->forall t,
 nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit false ((Addr 0x764b5,s)::t).
Proof.
 intros s0 s PRE (MEM & SP & SI & DI & BP & RD & WR & DF) BX t.
 pose proof (span_outer_above_read s0 (strtok_r_m3 s0) 4 (strtok_r_m3_frame s0) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (strtok_r_m3 s0) (4+s0 R_ESP)=cdecl_arg s0) in ARG.
 repeat x86_step;rewrite ARG in *.
 - apply N.eqb_eq in BC;unfold strtok_r_resume;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
 - assert (INPUT:strtok_r_input s0=cdecl_arg s0) by (unfold strtok_r_input;rewrite BC;reflexivity).
   apply N.eqb_neq in BC;assert (NZ:strtok_r_input s0<>0) by (rewrite INPUT;exact BC).
   pose proof (proj1 ((proj2 (proj2 PRE)) NZ)) as DF0.
   unfold strtok_r_seed_frame;psimpl;elimstore;psimpl;rewrite INPUT;repeat split;first[reflexivity|assumption|congruence].
Qed.
Lemma strtok_r_resume_segment:forall s0 s,strtok_r_pre s0 ->strtok_r_resume s0 s ->forall t,
 nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit false ((Addr 0x76508,s)::t).
Proof.
 intros s0 s PRE (MEM & SP & BX & DI & BP & RD & WR & DF & ZERO) t.
 pose proof (strtok_r_m3_state s0 PRE) as STATE.
 assert (INPUT:strtok_r_input s0=getmem 32 LittleE 4 (s0 V_MEM32) (strtok_r_state s0)) by (unfold strtok_r_input;rewrite ZERO;reflexivity).
 pose proof(strtok_r_state_cell_read s0(strtok_r_m3 s0)(strtok_r_m3_frame s0))as STATEARG.
 repeat x86_step;rewrite ?STATEARG in *;rewrite STATE in *;rewrite <-INPUT in *.
 - apply N.eqb_eq in BC;unfold strtok_r_restore;exists 0;psimpl;elimstore;psimpl.
   split;[left;exact (conj BC (conj eq_refl eq_refl))|];split;[apply strtok_r_m3_saved;exact (proj1 PRE)|];repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;pose proof (proj1 ((proj2 (proj2 PRE)) BC)) as DF0.
   unfold strtok_r_seed_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption|congruence].
Qed.
Lemma strtok_r_args_segment:forall s0 s,strtok_r_seed_frame s0 (strtok_r_m3 s0) 12 s ->strtok_r_input s0<>0 ->forall t,
 nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit false ((Addr 0x764c6,s)::t).
Proof.
 intros s0 s (MEM & SP & SI & BX & DI & BP & RD & WR & DF) NZ t.
 pose proof (span_outer_above_read s0 (strtok_r_m3 s0) 8 (strtok_r_m3_frame s0) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (strtok_r_m3 s0) (8+s0 R_ESP)=binary_arg2 s0) in ARG;repeat x86_step.
 unfold strtok_r_seed_frame,strtok_r_m5,strtok_r_m4;psimpl;elimstore;psimpl;rewrite ARG;repeat split;first[reflexivity|assumption].
Qed.
Lemma strtok_r_accept_segment:forall s0 s,strtok_r_pre s0 ->models x86typctx s ->strtok_r_seed_frame s0 (strtok_r_m5 s0) 28 s ->strtok_r_input s0<>0 ->forall t,
 nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit false ((Addr 0x764ce,s)::t).
Proof.
 intros s0 s PRE MDL F NZ t;ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply strtok_r_linked_welltyped|];intro CMDL.
 apply strtok_r_actual_accept_call;[exact PRE|exact NZ|exact CMDL|];unfold strtok_r_seed_frame in *;destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF).
 unfold strtok_r_m6;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
