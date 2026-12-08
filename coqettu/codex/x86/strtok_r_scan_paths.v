(* First scanner result, empty suffix, and setup of the second actual call. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_span_outer i386_span_transport i386_accept_span.

From Picinae.coqettu.codex.x86 Require Import i386_token_span.
From Picinae.coqettu.codex.x86 Require Import strtok_r_i386 strtok_r_memory strtok_r_second_memory strtok_r_result strtok_r_support strtok_r_reject_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strtok_r_skip_segment:forall s0 s,strtok_r_pre s0 ->strtok_r_skip_count s0 s ->forall t,
 nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit false ((Addr 0x764d3,s)::t).
Proof.
 intros s0 s PRE [NZ (skip & F & AX & SKIP)] t.
 destruct F as (MF & SAVED & SP & SI & BX & DI & BP & RD & WR & DF).
 pose proof(strtok_r_state_cell_read s0(s V_MEM32)MF)as STATEARG.
 pose proof (proj1 (strtok_r_seed_prefix_reads s0 (s V_MEM32) PRE NZ MF)) as INPUT.
 pose proof (INPUT skip (accept_span_nonzero _ _ _ _ (proj1 SKIP))) as BYTE.
 repeat x86_step.
 all: replace (skip+strtok_r_input s0) with (strtok_r_input s0+skip) in * by (clear;lia).
 all: rewrite BYTE in *;rewrite ?STATEARG in *.
 - apply N.eqb_eq in BC;unfold strtok_r_restore;exists 0;psimpl;elimstore;psimpl.
   split.
   + right;left;split;[exact NZ|];exists (s V_MEM32),skip.
     exact (conj MF (conj SAVED (conj SKIP (conj BC (conj eq_refl eq_refl))))).
   + split;[apply strtok_r_clear_saved;assumption|];repeat split;try reflexivity;try assumption.
     rewrite DF;symmetry;exact (proj1 ((proj2 (proj2 PRE)) NZ)).
 - apply N.eqb_neq in BC;unfold strtok_r_token_setup;split;[exact NZ|];exists skip;split.
   + unfold strtok_r_after_frame,strtok_r_token,token_start;psimpl;elimstore;psimpl;split;[exact MF|];split;[exact SAVED|];repeat split;first[reflexivity|assumption].
   + exact (conj SKIP BC).
Qed.
Lemma strtok_r_second_args_segment:forall s0 s,strtok_r_token_setup s0 s ->forall t,
 nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit false ((Addr 0x764dd,s)::t).
Proof.
 intros s0 s [NZ (skip & F & SKIP & BYTE)] t;destruct F as (MF & SAVED & SP & SI & BX & DI & BP & RD & WR & DF).
 pose proof (span_outer_above_read s0 (s V_MEM32) 8 MF ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (s V_MEM32) (8+s0 R_ESP)=binary_arg2 s0) in ARG;repeat x86_step.
 unfold strtok_r_second_before;split;[exact NZ|];exists skip,(s V_MEM32).
 split;[exact MF|];split;[exact SAVED|];split;[exact SKIP|];split;[exact BYTE|].
 unfold strtok_r_second_m2,strtok_r_second_m1;psimpl;elimstore;psimpl;rewrite ARG;repeat split;first[reflexivity|assumption].
Qed.
Lemma strtok_r_reject_segment:forall s0 s,strtok_r_pre s0 ->models x86typctx s ->strtok_r_second_before s0 s ->forall t,
 nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit false ((Addr 0x764e5,s)::t).
Proof.
 intros s0 s PRE MDL [NZ (skip & seed & MF & SS & SKIP & BYTE & MEM & SP & SI & BX & DI & BP & RD & WR & DF)] t.
 ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply strtok_r_linked_welltyped|];intro CMDL.
 apply (strtok_r_actual_reject_call s0 skip seed);[exact PRE|exact NZ|exact SKIP|exact BYTE|exact MF|exact SS|exact CMDL|].
 unfold strtok_r_second_frame,strtok_r_second_m3;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
