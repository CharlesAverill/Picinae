(* Actual saves/PIC, strlen count, copied strcpy arguments and ABI restore. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_deep_stack i386_binary_call i386_strings.
From Picinae.coqettu.codex.x86 Require Import strcat_i386 i386_append_memory strcat_memory strcat_copy_transport strcat_support strcat_length_call strcat_copy_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strcat_entry_segment:forall s0 t,nextinv strcat_linked (strcat_invs s0) strcat_exit false ((Addr 0x7602e,s0)::t).
Proof. intros;repeat x86_step;unfold strcat_initial,strcat_m2,strcat_m1;psimpl;repeat split;reflexivity. Qed.
Lemma strcat_pic_segment:forall s0 s,strcat_initial s0 (strcat_m2 s0) 8 s ->forall t,
 nextinv strcat_linked (strcat_invs s0) strcat_exit false ((Addr 0x76030,s)::t).
Proof.
 intros s0 s (MEM & SP & SI & DI & BP & RD & WR & DF) t;repeat x86_step;unfold strcat_initial,strcat_m3;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma strcat_setup_segment:forall s0 s,strcat_initial s0 (strcat_m3 s0) 8 s ->s R_EBX=0x76035 ->forall t,
 nextinv strcat_linked (strcat_invs s0) strcat_exit false ((Addr 0x76035,s)::t).
Proof.
 intros s0 s (MEM & SP & SI & DI & BP & RD & WR & DF) BX t.
 pose proof (append_above_read s0 (strcat_m3 s0) 4 (strcat_m3_frame s0) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (strcat_m3 s0) (4+s0 R_ESP)=cdecl_arg s0) in ARG.
 repeat x86_step;unfold strcat_frame,strcat_m4;psimpl;elimstore;psimpl;rewrite ARG;repeat split;first[reflexivity|assumption].
Qed.
Lemma strcat_length_segment:forall s0 s,append_pre s0 ->models x86typctx s ->strcat_frame s0 (strcat_m4 s0) 28 s ->forall t,
 nextinv strcat_linked (strcat_invs s0) strcat_exit false ((Addr 0x76043,s)::t).
Proof.
 intros s0 s PRE MDL F t;ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply strcat_linked_welltyped|];intro CMDL.
 apply strcat_strlen_call;[exact PRE|exact CMDL|];destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF).
 unfold strcat_frame,strcat_m5;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma strcat_copy_setup_segment:forall s0 s,strcat_length_count s0 s ->forall t,
 nextinv strcat_linked (strcat_invs s0) strcat_exit false ((Addr 0x76048,s)::t).
Proof.
 intros s0 s (d & F & AX & FIRST) t;destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF).
 pose proof (append_above_read s0 (strcat_m5 s0) 8 (strcat_m5_frame s0) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (strcat_m5 s0) (8+s0 R_ESP)=binary_arg2 s0) in ARG.
 repeat x86_step;unfold strcat_copy_before;exists d;split;[|exact FIRST].
 unfold strcat_frame,strcat_copy_m2,strcat_copy_m1,strcat_tail;psimpl;elimstore;psimpl;rewrite ARG.
 replace (d+cdecl_arg s0) with (cdecl_arg s0+d) by (clear;lia);repeat split;first[reflexivity|assumption].
Qed.
Lemma strcat_copy_segment:forall s0 s,append_pre s0 ->models x86typctx s ->strcat_copy_before s0 s ->forall t,
 nextinv strcat_linked (strcat_invs s0) strcat_exit false ((Addr 0x76051,s)::t).
Proof.
 intros s0 s PRE MDL (d & F & FIRST) t;ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply strcat_linked_welltyped|];intro CMDL.
 apply (strcat_actual_copy_call s0 d);[exact PRE|exact FIRST|exact CMDL|];destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF).
 unfold strcat_frame,strcat_copy_m3;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma strcat_restore_segment:forall s0 s,append_pre s0 ->strcat_copied s0 s ->forall t,
 nextinv strcat_linked (strcat_invs s0) strcat_exit false ((Addr 0x76056,s)::t).
Proof.
 intros s0 s PRE (d & k & F & FIRST & SOURCE) t;destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF).
 pose proof (strcat_endmem_saved s0 d k PRE FIRST (proj1 (proj2 SOURCE))) as [SAVEDSI SAVEDBX].
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND;repeat x86_step.
 unfold strcat_post;exists d,k;split;[exact FIRST|];split;[exact SOURCE|].
 unfold cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite SAVEDSI,SAVEDBX,(N.mod_small _ _ BOUND).
 repeat split;first[reflexivity|assumption].
Qed.
