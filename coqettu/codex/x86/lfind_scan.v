(* Executed lfind scan, first-match/absence result and complete ABI restore. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import lfind_i386 i386_array_search i386_array_pointer i386_array_callback i386_array_segments i386_linear_search lsearch_memory lfind_initial lfind_world lfind_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lfind_entry_segment:forall s0 order t,
 nextinv' lfind_i386(lfind_invs s0 order)lfind_exit false((Addr 0x6e14f,s0)::t).
Proof.
 intros;repeat array_segment_step;unfold lfind_initialized,lfind_seed,lfind_save4,lfind_save3,lfind_save2,lfind_save1.
 psimpl;elimstore;psimpl;repeat split;reflexivity.
Qed.
Lemma lfind_setup_segment:forall s0 order s,lfind_pre s0 ->lfind_initialized s0 s ->forall t,
 nextinv' lfind_i386(lfind_invs s0 order)lfind_exit false((Addr 0x6e158,s)::t).
Proof.
 intros s0 order s PRE(MEM & SP & IDX & RD & WR & DF)t.
 pose proof(lfind_seed_world s0 PRE)as WORLD.
 pose proof WORLD as(SAVED & (RA & KEY & BASE & NP & WIDTH & CMP) & COUNT & DATA).
 repeat array_segment_step;unfold lfind_loop;exists 0;split;[apply linear_scan_initial|].
 unfold lfind_running,lfind_registers;psimpl;elimstore;psimpl;rewrite NP,BASE,COUNT.
 split;[exact WORLD|];repeat split;try first[reflexivity|assumption].
 unfold linear_element,array_element;rewrite N.mul_0_r,N.add_0_r,N.mod_small by(unfold binary_arg2;apply getmem_bound);reflexivity.
Qed.
Lemma lfind_loop_segment:forall s0 order s,lfind_loop s0 order s ->forall t,
 nextinv' lfind_i386(lfind_invs s0 order)lfind_exit false((Addr 0x6e16b,s)::t).
Proof.
 intros s0 order s(k & SCAN & WORLD & (SP & IDX & NC & CUR & RD & WR & DF))t.
 pose proof(linear_count_bound s0)as TOTAL;pose proof(proj1 SCAN)as KB.
 repeat array_segment_step.
 - assert(EQ:k=linear_count s0)by(apply N.eqb_eq in BC;rewrite N.mod_small in BC by(clear - KB TOTAL;lia);exact BC).
   rewrite EQ in *;unfold lfind_exhausted;split;[exact SCAN|].
   unfold lfind_running,lfind_registers;psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
 - assert(NE:k<>linear_count s0)by(apply N.eqb_neq in BC;rewrite N.mod_small in BC by(clear - KB TOTAL;lia);exact BC).
   unfold lfind_ready;exists k;split;[exact SCAN|];split;[clear - KB NE;lia|].
   unfold lfind_running,lfind_registers;psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
Qed.
Lemma lfind_advance_segment:forall s0 order s,lfind_advance s0 order s ->forall t,
 nextinv' lfind_i386(lfind_invs s0 order)lfind_exit false((Addr 0x6e164,s)::t).
Proof.
 intros s0 order s(k & SCAN & LT & WORLD & (SP & IDX & NC & CUR & RD & WR & DF))t.
 pose proof WORLD as(SAVED & (RA & KEY & BASE & NP & WIDTH & CMP) & COUNT & DATA).
 pose proof(linear_count_bound s0)as TOTAL;assert(KB:k+1<2^32)by(clear - LT TOTAL;lia).
 repeat array_segment_step;unfold lfind_loop;exists(k+1);split;[exact SCAN|].
 unfold lfind_running,lfind_registers;psimpl;elimstore;psimpl;rewrite WIDTH;replace(1+k)with(k+1)by(clear;lia);rewrite ?(N.mod_small _ _ KB).
 unfold linear_element;rewrite array_element_next;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
Qed.
Lemma lfind_compared_segment:forall s0 order s,lfind_compared s0 order s ->forall t,
 nextinv' lfind_i386(lfind_invs s0 order)lfind_exit false((Addr 0x6e17d,s)::t).
Proof.
 intros s0 order s(k & value & SCAN & LT & (WORLD & (SP & IDX & NC & CUR & RD & WR & DF)) & BX & AX & CMP)t.
 repeat array_segment_step.
 - assert(EQ:order k=Eq)by(apply(proj1(comparison_word_zero _ _ CMP));apply N.eqb_eq;exact BC).
   unfold lfind_restore;exists(linear_element s0 k);split;[apply linear_first_hit;assumption|].
   psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
 - assert(NO:order k<>Eq)by(apply(linear_callback_nonzero _ value CMP);intro EQ;rewrite EQ in BC;discriminate).
   unfold lfind_advance;exists k;split;[apply linear_scan_advance;assumption|];split;[exact LT|].
   unfold lfind_running,lfind_registers;psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
Qed.
Lemma lfind_empty_segment:forall s0 order s,lfind_exhausted s0 order s ->forall t,
 nextinv' lfind_i386(lfind_invs s0 order)lfind_exit false((Addr 0x6e186,s)::t).
Proof.
 intros s0 order s(SCAN & WORLD & (SP & IDX & NC & CUR & RD & WR & DF))t.
 repeat array_segment_step;unfold lfind_restore;exists 0;split;[apply linear_first_exhausted;exact SCAN|].
 psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
Qed.
Lemma lfind_restore_segment:forall s0 order s,lfind_pre s0 ->lfind_restore s0 order s ->forall t,
 nextinv' lfind_i386(lfind_invs s0 order)lfind_exit false((Addr 0x6e188,s)::t).
Proof.
 intros s0 order s PRE(value & RESULT & WORLD & BX & SP & RD & WR & DF)t.
 pose proof(proj1 WORLD)as(SBP & SDI & SSI & SBX);pose proof((proj1 PRE)R_ESP 32 eq_refl)as BOUND.
 repeat array_segment_step;unfold lfind_post;exists value;split;[exact RESULT|];split;[exact WORLD|].
 psimpl;elimstore;psimpl;split.
 - unfold cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite SBX,SSI,SDI,SBP,(N.mod_small _ _ BOUND);repeat split;first[reflexivity|assumption].
 - exact DF.
Qed.
