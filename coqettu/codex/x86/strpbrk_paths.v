(* Actual prolog/PIC/setup, result test and callee-saved restoration. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_unary_call i386_binary_call i386_calls i386_strings i386_span_stack i386_string_span i386_zero_call strcspn_i386 strcspn_support memset_i386 strchrnul_support strchrnul_i386 strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_span_outer strpbrk_i386 strpbrk_support strpbrk_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strpbrk_entry_segment:forall s0,strpbrk_pre s0 ->forall t,
 nextinv strpbrk_linked (strpbrk_invs s0) strpbrk_exit false ((Addr 0x76385,s0)::t).
Proof.
 intros s0 PRE t;pose proof (proj1 (proj2 PRE)) as DF;repeat x86_step.
 unfold strpbrk_call_frame,unary_frame,strpbrk_m1,unary_m1,save_ebx_memory;psimpl;repeat split;first[reflexivity|exact DF].
Qed.
Lemma strpbrk_pic_segment:forall s0 s,strpbrk_call_frame s0 (strpbrk_m1 s0) 4 s ->forall t,
 nextinv strpbrk_linked (strpbrk_invs s0) strpbrk_exit false ((Addr 0x76386,s)::t).
Proof.
 intros s0 s [(MEM & SP & SI & DI & BP & RD & WR) DF] t;repeat x86_step.
 unfold strpbrk_call_frame,unary_frame,strpbrk_m2,unary_m2,unary_m1;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma strpbrk_setup_segment:forall s0 s,strpbrk_call_frame s0 (strpbrk_m2 s0) 4 s ->s R_EBX=0x7638b ->forall t,
 nextinv strpbrk_linked (strpbrk_invs s0) strpbrk_exit false ((Addr 0x7638b,s)::t).
Proof.
 intros s0 s [(MEM & SP & SI & DI & BP & RD & WR) DF] BX t;repeat x86_step.
 unfold strpbrk_call_frame,unary_frame,strpbrk_m4,binary_m4,binary_m3,strpbrk_got,strpbrk_m2 in *;psimpl;elimstore;psimpl.
 rewrite !unary_m2_stack by (clear;lia);unfold cdecl_arg,binary_arg2;repeat split;first[reflexivity|assumption].
Qed.
Lemma strpbrk_call_segment:forall s0 s,strpbrk_pre s0 ->models x86typctx s ->strpbrk_call_frame s0 (strpbrk_m4 s0) 28 s ->s R_EBX=strpbrk_got ->forall t,
 nextinv strpbrk_linked (strpbrk_invs s0) strpbrk_exit false ((Addr 0x7639c,s)::t).
Proof.
 intros s0 s PRE MDL [F DF] BX t;ISA_invseek.
 eapply models_after_steps with (t1:=nil);[exact MDL|apply strpbrk_linked_welltyped|];intro CMDL.
 apply strpbrk_actual_call;[exact PRE|exact CMDL| |].
 - unfold strpbrk_call_frame,unary_frame in *;destruct F as (MEM & SP & SI & DI & BP & RD & WR).
   unfold strpbrk_m5,binary_entry_memory;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
 - psimpl;exact BX.
Qed.
Lemma strpbrk_count_segment:forall s0 s,strpbrk_pre s0 ->strpbrk_count s0 s ->forall t,
 nextinv strpbrk_linked (strpbrk_invs s0) strpbrk_exit false ((Addr 0x763a1,s)::t).
Proof.
 intros s0 s PRE (k & F & AX & STOP) t;unfold strpbrk_after_frame in F;destruct F as (MF & SAV & SP & SI & DI & BP & RD & WR & DF).
 pose proof (span_outer_above_read s0 (s V_MEM32) 4 MF ltac:(clear;lia)) as ARG.
 pose proof (string_span_prefix_nonzero _ _ _ _ (proj1 STOP)) as PREFIX.
 pose proof (MF (cdecl_arg s0+k) 1 (span_outer_input_byte_avoids s0 k PRE PREFIX)) as BYTE.
 repeat x86_step.
 all: unfold strpbrk_restore,strpbrk_after_frame;psimpl;elimstore;psimpl.
 all: rewrite ARG in *;fold (cdecl_arg s0) in *.
 all: replace (k+cdecl_arg s0) with (cdecl_arg s0+k) in * by (clear;lia).
 all: rewrite BYTE in *.
 all: split;[repeat split;first[exact MF|exact SAV|assumption|reflexivity]|].
 all: unfold strpbrk_result;exists k;split;[exact STOP|];unfold strpbrk_value.
 all: match goal with H:(_=?0)=_ |- _ =>rewrite H end;reflexivity.
Qed.
Lemma strpbrk_restore_segment:forall s0 s,strpbrk_pre s0 ->strpbrk_restore s0 s ->forall t,
 nextinv strpbrk_linked (strpbrk_invs s0) strpbrk_exit false ((Addr 0x763ad,s)::t).
Proof.
 intros s0 s PRE [F RESULT] t;unfold strpbrk_after_frame in F;destruct F as (MF & SAV & SP & SI & DI & BP & RD & WR & DF).
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as SPBOUND;clear PRE;repeat x86_step.
 unfold strpbrk_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite SAV,(N.mod_small _ _ SPBOUND).
 repeat split;first[exact MF|exact DF|exact RESULT|assumption|reflexivity].
Qed.
