Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_byte_copy_word i386_search_arith
 i386_calls i386_call_pair pc_thunk_ax_i386 memset_i386 memset_support.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy i386_bounded_copy_call stpncpy_i386 stpncpy_support stpncpy_paths_bytes.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma stpncpy_check_segment:forall s0 s (PRE0:bounded_copy_pre s0) t1,stpncpy_check s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x31359,s)::t1).
Proof.
 intros s0 s PRE0 t1 (h & k & z & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST & ZLEGAL) & POS & AX & DX & CX).
 destruct z.
 - destruct (ZLEGAL eq_refl) as [_ ZERO].
   pose proof (bounded_copy_terminated_source_zero s0 h k true PRE0 POS PREFIX ZERO) as READ.
   repeat x86_step.
   all: unfold stpncpy_padding,stpncpy_maybe_run,stpncpy_frame,stpncpy_direct,stpncpy_run;psimpl;elimstore;psimpl;rewrite READ in *;csimpl;try contradiction.
   exists h,k,true. repeat split;try reflexivity;try assumption;try exact ZLEGAL.
   unfold bounded_copy_stop;repeat split;try assumption;right;exact ZERO.
 - pose proof (bounded_copy_source_byte s0 h k PRE0 POS PREFIX) as READ.
   repeat x86_step.
   all: unfold stpncpy_padding,stpncpy_maybe_run,stpncpy_frame,stpncpy_direct,stpncpy_run;psimpl;elimstore;psimpl;
     cbn [bounded_copy_terminated] in *;rewrite READ in *;csimpl.
   + exists h,k,false. cbn [bounded_copy_terminated]. repeat split;try reflexivity;try assumption;try discriminate.
     unfold bounded_copy_stop;repeat split;try assumption;right;exact BC.
   + exists h,k. repeat split;first[reflexivity|assumption].
Qed.
Lemma stpncpy_tail_segment:forall s0 s (PRE0:bounded_copy_pre s0) t1,stpncpy_tail s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x313c9,s)::t1).
Proof.
 intros s0 s PRE0 t1 (h & k & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & AX & SI & CX).
 repeat x86_step.
 all: unfold stpncpy_padding,stpncpy_maybe_run,stpncpy_tail,stpncpy_run,stpncpy_frame;psimpl;elimstore;psimpl;csimpl.
 - assert (DONE:k=bounded_copy_count s0).
   { set (n:=bounded_copy_count s0) in *;clearbody n;clear - K BC;lia. }
   exists h,k,false. cbn [bounded_copy_terminated].
   repeat split;try reflexivity;try assumption;try discriminate.
   unfold bounded_copy_stop;repeat split;try assumption;left;exact DONE.
 - pose proof (bounded_copy_count_positive s0 k K BC) as POS.
   pose proof (bounded_copy_source_byte s0 h k PRE0 POS PREFIX) as READ. rewrite READ in *.
   exists h,k,true. unfold bounded_copy_terminated;cbn. rewrite BC0.
   repeat split;try reflexivity;try assumption;try (intros _;split;assumption).
   unfold bounded_copy_stop;repeat split;try assumption;right;exact BC0.
 - pose proof (bounded_copy_count_positive s0 k K BC) as POS.
   pose proof (bounded_copy_source_byte s0 h k PRE0 POS PREFIX) as READ. rewrite READ in *.
   rewrite bounded_copy_step1. exists h,(k+1). rewrite bounded_copy_remaining_next by exact POS.
   split.
   + split;[repeat split;first[reflexivity|assumption]|]. split.
     * set (n:=bounded_copy_count s0) in *;clearbody n;clear - POS;lia.
     * split.
       -- apply prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;exact BC0].
       -- apply bounded_copy_history_advance with (k:=k);[lia|exact HIST].
   + repeat split;try reflexivity;f_equal;clear;lia.
Qed.
