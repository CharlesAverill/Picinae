(* Actual saves/PIC, original pointer-cell read, NULL and nested-call setup. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_binary_call i386_calls i386_span_outer.
From Picinae.coqettu.codex.x86 Require Import strsep_i386 strsep_memory strsep_result strsep_support strsep_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strsep_entry_segment:forall s0 t,nextinv strsep_linked (strsep_invs s0) strsep_exit false ((Addr 0x763e7,s0)::t).
Proof. intros;repeat x86_step;unfold strsep_initial,strsep_m2,strsep_m1;psimpl;repeat split;reflexivity. Qed.
Lemma strsep_pic_segment:forall s0 s,strsep_initial s0 (strsep_m2 s0) 8 s ->forall t,
 nextinv strsep_linked (strsep_invs s0) strsep_exit false ((Addr 0x763e9,s)::t).
Proof.
 intros s0 s (MEM & SP & SI & DI & BP & RD & WR & DF) t;repeat x86_step;unfold strsep_initial,strsep_m3;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma strsep_setup_segment:forall s0 s,strsep_pre s0 ->strsep_initial s0 (strsep_m3 s0) 8 s ->s R_EBX=0x763ee ->forall t,
 nextinv strsep_linked (strsep_invs s0) strsep_exit false ((Addr 0x763ee,s)::t).
Proof.
 intros s0 s PRE (MEM & SP & SI & DI & BP & RD & WR & DF) BX t.
 pose proof (span_outer_above_read s0 (strsep_m3 s0) 4 (strsep_m3_frame s0) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (strsep_m3 s0) (4+s0 R_ESP)=cdecl_arg s0) in ARG.
 pose proof (strsep_m3_pointer s0 PRE) as POINTER;repeat x86_step.
 all: rewrite ARG in *;rewrite POINTER in *.
 - apply N.eqb_eq in BC;unfold strsep_restore;psimpl;elimstore;psimpl.
   split;[left;exact (conj BC eq_refl)|];split;[apply strsep_m3_saved;exact (proj1 PRE)|];repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;pose proof (proj1 ((proj2 (proj2 PRE)) BC)) as DF0.
   unfold strsep_seed_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption|congruence].
Qed.
Lemma strsep_args_segment:forall s0 s,strsep_seed_frame s0 (strsep_m3 s0) 12 s ->strsep_input s0<>0 ->forall t,
 nextinv strsep_linked (strsep_invs s0) strsep_exit false ((Addr 0x76401,s)::t).
Proof.
 intros s0 s (MEM & SP & SI & BX & DI & BP & RD & WR & DF) NZ t.
 pose proof (span_outer_above_read s0 (strsep_m3 s0) 8 (strsep_m3_frame s0) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (strsep_m3 s0) (8+s0 R_ESP)=binary_arg2 s0) in ARG;repeat x86_step.
 unfold strsep_seed_frame,strsep_m5,strsep_m4;psimpl;elimstore;psimpl;rewrite ARG;repeat split;first[reflexivity|assumption].
Qed.
Lemma strsep_call_segment:forall s0 s,strsep_pre s0 ->models x86typctx s ->strsep_seed_frame s0 (strsep_m5 s0) 28 s ->strsep_input s0<>0 ->forall t,
 nextinv strsep_linked (strsep_invs s0) strsep_exit false ((Addr 0x76409,s)::t).
Proof.
 intros s0 s PRE MDL F NZ t;ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply strsep_linked_welltyped|];intro CMDL.
 apply strsep_actual_call;[exact PRE|exact NZ|exact CMDL|];unfold strsep_seed_frame in *;destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF).
 unfold strsep_m6;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
