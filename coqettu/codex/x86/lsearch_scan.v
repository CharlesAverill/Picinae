(* Actual setup, count test, cursor advance and hit/restore machine segments. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import lsearch_i386 i386_array_search i386_array_pointer i386_array_callback i386_array_segments i386_linear_search lsearch_memory lsearch_initial lsearch_world lsearch_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_setup_segment:forall s0 order s,lsearch_pre s0 ->lsearch_initialized s0 s ->forall t,
 nextinv' lsearch_i386 (lsearch_invs s0 order) lsearch_exit false ((Addr 0x6e0e7,s)::t).
Proof.
 intros s0 order s PRE (MEM & SP & BP & RD & WR & DF) t.
 pose proof (lsearch_seed_world s0 PRE) as WORLD.
 pose proof WORLD as (SAVED & (RA & KEY & BASE & NP & WIDTH & CMP) & COUNT & DATA).
 repeat array_segment_step;unfold lsearch_loop;exists 0;split;[apply linear_scan_initial|].
 unfold lsearch_running,lsearch_registers;psimpl;elimstore;psimpl;rewrite NP,BASE,COUNT.
 split;[exact WORLD|];repeat split;try first[reflexivity|assumption].
 unfold linear_element,array_element;rewrite N.mul_0_r,N.add_0_r,N.mod_small by (unfold binary_arg2;apply getmem_bound);reflexivity.
Qed.
Lemma lsearch_loop_segment:forall s0 order s,lsearch_loop s0 order s ->forall t,
 nextinv' lsearch_i386 (lsearch_invs s0 order) lsearch_exit false ((Addr 0x6e0fa,s)::t).
Proof.
 intros s0 order s (k & SCAN & WORLD & (SP & BP & DI & BX & RD & WR & DF)) t.
 pose proof (linear_count_bound s0) as TOTAL;pose proof (proj1 SCAN) as KBOUND.
 repeat array_segment_step.
 - assert (EQ:k=linear_count s0).
   { apply N.eqb_eq in BC;rewrite N.mod_small in BC by (clear - KBOUND TOTAL;lia);exact BC. }
   rewrite EQ in *;unfold lsearch_exhausted;split;[exact SCAN|].
   unfold lsearch_running,lsearch_registers;psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
 - assert (NE:k<>linear_count s0).
   { apply N.eqb_neq in BC;rewrite N.mod_small in BC by (clear - KBOUND TOTAL;lia);exact BC. }
   unfold lsearch_ready;exists k;split;[exact SCAN|];split;[clear - KBOUND NE;lia|].
   unfold lsearch_running,lsearch_registers;psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
Qed.
Lemma lsearch_advance_segment:forall s0 order s,lsearch_advance s0 order s ->forall t,
 nextinv' lsearch_i386 (lsearch_invs s0 order) lsearch_exit false ((Addr 0x6e0f3,s)::t).
Proof.
 intros s0 order s (k & SCAN & LT & WORLD & (SP & BP & DI & BX & RD & WR & DF)) t.
 pose proof WORLD as (SAVED & (RA & KEY & BASE & NP & WIDTH & CMP) & COUNT & DATA).
 pose proof (linear_count_bound s0) as TOTAL.
 assert (KB:k+1<2^32) by (clear - LT TOTAL;lia).
 repeat array_segment_step;unfold lsearch_loop;exists(k+1);split;[exact SCAN|].
 unfold lsearch_running,lsearch_registers;psimpl;elimstore;psimpl;rewrite WIDTH;replace (1+k) with (k+1) by (clear;lia);rewrite ?(N.mod_small _ _ KB).
 unfold linear_element;rewrite array_element_next;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
Qed.
Lemma lsearch_compared_segment:forall s0 order s,lsearch_compared s0 order s ->forall t,
 nextinv' lsearch_i386 (lsearch_invs s0 order) lsearch_exit false ((Addr 0x6e10c,s)::t).
Proof.
 intros s0 order s (k & value & SCAN & LT & (WORLD & (SP & BP & DI & BX & RD & WR & DF)) & SI & AX & CMP) t.
 repeat array_segment_step.
 - assert (EQ:order k=Eq).
   { apply (proj1(comparison_word_zero _ _ CMP));apply N.eqb_eq;exact BC. }
   unfold lsearch_restore;exists (linear_element s0 k);split.
   + left;exists k;exact(conj LT (conj (proj2 SCAN) (conj EQ (conj eq_refl WORLD)))).
   + split;[exact(conj (proj1 WORLD) (proj1(proj2 WORLD)))|].
     psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
 - assert (NO:order k<>Eq).
   { apply (linear_callback_nonzero _ value CMP);intro EQ;rewrite EQ in BC;discriminate. }
   unfold lsearch_advance;exists k;split;[apply linear_scan_advance;assumption|];split;[exact LT|].
   unfold lsearch_running,lsearch_registers;psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
Qed.
Lemma lsearch_restore_segment:forall s0 order s,lsearch_pre s0 ->lsearch_restore s0 order s ->forall t,
 nextinv' lsearch_i386 (lsearch_invs s0 order) lsearch_exit false ((Addr 0x6e145,s)::t).
Proof.
 intros s0 order s PRE (value & EFFECTS & FINAL & SI & SP & RD & WR & DF) t.
 pose proof (proj1 FINAL) as (SAVEDBP & SAVEDDI & SAVEDSI & SAVEDBX & GOT).
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND.
 repeat array_segment_step;unfold lsearch_post;exists value;split;[exact EFFECTS|];split;[exact FINAL|].
 psimpl;elimstore;psimpl;split.
 - unfold cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite SAVEDBX,SAVEDSI,SAVEDDI,SAVEDBP,(N.mod_small _ _ BOUND);repeat split;first[reflexivity|assumption].
 - exact DF.
Qed.
