Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_byte_copy_word i386_search_arith
 i386_calls i386_call_pair pc_thunk_ax_i386 memset_i386 memset_support.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy i386_bounded_copy_call stpncpy_i386 stpncpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma bounded_copy_history_advance:forall h k j,k<=j ->bounded_copy_history k h ->bounded_copy_history j h.
Proof. intros [i|] k j K H;cbn [bounded_copy_history] in *;[lia|exact I]. Qed.
Lemma bounded_copy_count_positive:forall s0 k,k<=bounded_copy_count s0 ->bounded_copy_count s0-k<>0 ->k<bounded_copy_count s0.
Proof. intros s0 k K NE;set (n:=bounded_copy_count s0) in *;clearbody n;clear - K NE;lia. Qed.
Lemma bounded_copy_remaining_next:forall s0 k,k<bounded_copy_count s0 ->
 msub 32 (bounded_copy_count s0-k) 1=bounded_copy_count s0-(k+1).
Proof.
 intros s0 k K. pose proof (bounded_copy_count_bound s0) as B.
 rewrite msub_sub by (set (n:=bounded_copy_count s0) in *;clearbody n;clear - K;lia).
 rewrite N.mod_small by (set (n:=bounded_copy_count s0) in *;clearbody n;clear - B;lia).
 set (n:=bounded_copy_count s0) in *;clearbody n;clear - K;lia.
Qed.
Lemma stpncpy_choose_segment:forall s0 s t1,stpncpy_direct s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x31321,s)::t1).
Proof.
 intros s0 s t1 (h & k & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & AX & DX & CX).
 repeat x86_step.
 all: unfold stpncpy_direct,stpncpy_run,stpncpy_frame;psimpl;exists h,k;repeat split;first[reflexivity|assumption].
Qed.
Lemma stpncpy_align_segment:forall s0 s t1,stpncpy_direct s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x3133a,s)::t1).
Proof.
 intros s0 s t1 (h & k & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & AX & DX & CX).
 repeat x86_step.
 all: unfold stpncpy_direct,stpncpy_run,stpncpy_frame;psimpl;csimpl.
 - exists h,k;repeat split;first[reflexivity|assumption].
 - split;[exists h,k;repeat split;first[reflexivity|assumption]|exact BC0].
 - split;[exists h,k;repeat split;first[reflexivity|assumption]|exact BC0].
Qed.
Lemma stpncpy_aligned_count_segment:forall s0 s t1,stpncpy_direct s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x31351,s)::t1).
Proof.
 intros s0 s t1 (h & k & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & AX & DX & CX).
 repeat x86_step.
 all: unfold stpncpy_direct,stpncpy_check,stpncpy_maybe_run,stpncpy_run,stpncpy_frame;psimpl;csimpl.
 - split;[exists h,k;repeat split;first[reflexivity|assumption]|exact BC].
 - exists h,k,false. cbn [bounded_copy_terminated].
   repeat split;try reflexivity;try assumption;try discriminate.
   eapply bounded_copy_count_positive;[exact K|exact BC].
Qed.
Lemma stpncpy_align_byte_segment:forall s0 s (PRE0:bounded_copy_pre s0) t1,
 stpncpy_direct s0 s /\s R_ECX<>0 ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x31346,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(h & k & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & AX & DX & CX) NZ].
 rewrite CX in NZ. pose proof (bounded_copy_count_positive s0 k K NZ) as POS.
 pose proof (bounded_copy_source_byte s0 h k PRE0 POS PREFIX) as READ.
 repeat x86_step.
 all: unfold stpncpy_direct,stpncpy_check,stpncpy_maybe_run,stpncpy_run,stpncpy_frame;psimpl;elimstore;psimpl;rewrite READ in *;csimpl.
 - exists h,k,true. unfold bounded_copy_terminated;cbn. rewrite BC.
   repeat split;try reflexivity;try assumption;try (intros _;split;assumption).
 - rewrite bounded_copy_step1. exists h,(k+1).
   rewrite bounded_copy_remaining_next by exact POS.
   split.
   + split;[repeat split;first[reflexivity|assumption]|].
     split.
     * set (n:=bounded_copy_count s0) in *;clearbody n;clear - POS;lia.
     * split.
       -- apply prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;exact BC].
       -- apply bounded_copy_history_advance with (k:=k);[lia|exact HIST].
   + repeat split;try reflexivity;f_equal;clear;lia.
Qed.
Lemma stpncpy_tail_enter_segment:forall s0 s t1,stpncpy_direct s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x3132a,s)::t1).
Proof.
 intros s0 s t1 (h & k & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & AX & DX & CX).
 repeat x86_step. unfold stpncpy_tail,stpncpy_run,stpncpy_frame;psimpl.
 exists h,k;repeat split;first[reflexivity|assumption].
Qed.
Lemma stpncpy_exhausted_segment:forall s0 s t1,stpncpy_direct s0 s /\s R_ECX=0 ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x313f0,s)::t1).
Proof.
 intros s0 s t1 [(h & k & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & AX & DX & CX) ZERO].
 rewrite CX in ZERO. assert (DONE:k=bounded_copy_count s0).
 { set (n:=bounded_copy_count s0) in *;clearbody n;clear - K ZERO;lia. }
 repeat x86_step. unfold stpncpy_padding,stpncpy_maybe_run,stpncpy_frame;psimpl.
 exists h,k,false. cbn [bounded_copy_terminated].
 repeat split;try reflexivity;try assumption;try discriminate.
 unfold bounded_copy_stop. repeat split;try assumption;left;exact DONE.
Qed.
