(* Executed right interval update, including the caller's mutable base slot. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common.
From Picinae.coqettu.codex.x86 Require Import bsearch_i386 i386_array_search i386_array_pointer i386_array_segments bsearch_memory bsearch_world bsearch_support bsearch_base_update.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma array_right_count:forall count,0<count ->count<2^32 ->
 msub 32 (msub 32 count 1) (count/2)=count-count/2-1.
Proof.
 intros count POS BOUND;pose proof (binary_midpoint count POS) as MID.
 rewrite (msub_sub 32 count 1) by (clear - POS;lia).
 rewrite (N.mod_small (count-1) (2^32)) by (clear - BOUND;lia).
 rewrite msub_sub by (clear - MID;lia).
 rewrite N.mod_small by (clear - BOUND;lia);clear - MID;lia.
Qed.
Lemma bsearch_right_segment:forall s0 order s,bsearch_pre s0 ->bsearch_right s0 order s ->forall t,
 nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit false ((Addr 0x750ae,s)::t).
Proof.
 intros s0 order s PRE (lo & count & RANGE & POS & (WORLD & (SP & BX & DI & RD & WR & DF)) & SI & BP) t.
 assert (BOUND:count<2^32).
 { pose proof (proj1 RANGE) as LIMIT;pose proof (bsearch_count_bound s0) as TOTAL;clear - LIMIT TOTAL;lia. }
 pose proof (bsearch_update_base_world s0 lo (lo+count/2+1) (s V_MEM32) PRE WORLD) as NEXT.
 repeat array_segment_step;unfold bsearch_loop;exists (lo+count/2+1),(count-count/2-1);split;[exact RANGE|].
 unfold bsearch_running,bsearch_registers;psimpl;elimstore;psimpl.
 rewrite array_right_count by assumption;unfold search_element in *.
 replace (1+lo+count/2) with (lo+count/2+1) by (clear;lia).
 rewrite <-(setmem_mod_r 32 LittleE 4 (s V_MEM32) (8+s0 R_ESP)),array_element_next.
 split;[exact NEXT|];repeat split;first[reflexivity|assumption].
Qed.
