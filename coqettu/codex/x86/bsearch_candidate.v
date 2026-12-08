(* Executed midpoint, signed multiply low word and copied comparator arguments. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import bsearch_i386 i386_array_search i386_array_pointer i386_array_segments bsearch_memory bsearch_world bsearch_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma array_candidate_address:forall base width lo mid,
 ((scast 32 64 mid*scast 32 64 width)+array_element base width lo) mod 2^32=
 array_element base width (lo+mid).
Proof.
 intros;rewrite <-mp2_add_l,array_signed_product,N.add_comm,mp2_add_r.
 replace (mid*width) with (width*mid) by (clear;nia).
 change (array_element (array_element base width lo) width mid=array_element base width (lo+mid));apply array_element_offset.
Qed.
Lemma bsearch_candidate_segment:forall s0 order s,bsearch_nonempty s0 order s ->forall t,
 nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit false ((Addr 0x7508a,s)::t).
Proof.
 intros s0 order s (lo & count & RANGE & POS & WORLD & (SP & BX & DI & RD & WR & DF)) t.
 pose proof WORLD as (SAVED & (RA & KEY & BASE & NC & WIDTH & CMP) & DATA).
 pose proof (bsearch_count_bound s0) as NBOUND.
 assert (BOUND:count<2^32) by (pose proof (proj1 RANGE) as LIMIT;clear - NBOUND LIMIT;lia).
 repeat array_segment_step;unfold bsearch_candidate;exists lo,count;split;[exact RANGE|];split;[exact POS|].
 psimpl;elimstore;psimpl;rewrite ?array_half_shift;split.
 - unfold bsearch_running,bsearch_registers;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
 - split;[reflexivity|];rewrite BASE;unfold search_element;apply array_candidate_address.
Qed.
Lemma bsearch_arguments_segment:forall s0 order s,bsearch_candidate s0 order s ->forall t,
 nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit false ((Addr 0x7509a,s)::t).
Proof.
 intros s0 order s (lo & count & RANGE & POS & (WORLD & (SP & BX & DI & RD & WR & DF)) & SI & DX) t.
 pose proof WORLD as (SAVED & (RA & KEY & BASE & NC & WIDTH & CMP) & DATA).
 assert (KEYREAD:getmem 32 LittleE 4 (bsearch_push1 s0 (lo+count/2) (s V_MEM32)) (4+s0 R_ESP)=cdecl_arg s0).
 { unfold bsearch_push1;rewrite bsearch_stack_store_above by (clear;lia);exact KEY. }
 repeat array_segment_step;unfold bsearch_callsite;exists lo,count,(s V_MEM32);split;[exact RANGE|];split;[exact POS|];split;[exact WORLD|].
 unfold bsearch_registers,bsearch_push2,bsearch_push1;psimpl;elimstore;psimpl.
 unfold bsearch_push1 in KEYREAD;rewrite ?KEYREAD,?KEY;repeat split;first[reflexivity|assumption].
Qed.
