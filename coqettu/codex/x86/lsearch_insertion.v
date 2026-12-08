(* Actual exhausted-scan count update and append-call argument construction. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_deep_stack.
From Picinae.coqettu.codex.x86 Require Import lsearch_i386 i386_array_search i386_array_pointer i386_array_segments i386_linear_search lsearch_memory lsearch_world lsearch_support lsearch_insert_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_insert_address:forall base width count,
 (base+scast 32 64 width*scast 32 64 count) mod 2^32=array_element base width count.
Proof. intros;rewrite <-mp2_add_r,array_signed_product,mp2_add_r;reflexivity. Qed.
Lemma lsearch_insert_store:forall m p base width count,
 setmem 32 LittleE 4 m p (base+scast 32 64 width*scast 32 64 count)=setmem 32 LittleE 4 m p (array_element base width count).
Proof.
 intros;rewrite <-(setmem_mod_r 32 LittleE 4 m p (base+scast 32 64 width*scast 32 64 count)) at 1.
 change (4*8) with 32;rewrite lsearch_insert_address;reflexivity.
Qed.
Lemma lsearch_insertion_segment:forall s0 order s,lsearch_pre s0 ->lsearch_insert_pre s0 ->lsearch_exhausted s0 order s ->forall t,
 nextinv' lsearch_i386 (lsearch_invs s0 order) lsearch_exit false ((Addr 0x6e115,s)::t).
Proof.
 intros s0 order s PRE INSERT (SCAN & WORLD & (SP & BP & DI & BX & RD & WR & DF)) t.
 pose proof (eq_trans DF (proj1 INSERT)) as SDF0.
 pose proof WORLD as (SAVED & (RA & KEY & BASE & NP & WIDTH & CMP) & COUNT & DATA).
 assert (FINAL:lsearch_final_memory s0 (linear_increment_memory s0 (s V_MEM32))) by (apply lsearch_increment_final;assumption).
 pose proof FINAL as ((SBP & SDI & SSI & SBX & GOT) & (NRA & NKEY & NBASE & NNP & NWIDTH & NCMP)).
 assert (KEYREAD:getmem 32 LittleE 4 (lsearch_copy_arg1 s0 (s V_MEM32)) (4+s0 R_ESP)=cdecl_arg s0).
 { unfold lsearch_copy_arg1;rewrite lsearch_stack_above by (clear;lia);exact NKEY. }
 assert (WIDTHREAD:getmem 32 LittleE 4 (lsearch_copy_arg2 s0 (s V_MEM32)) (16+s0 R_ESP)=linear_width s0).
 { unfold lsearch_copy_arg2,lsearch_copy_arg1;rewrite !lsearch_stack_above by (clear;lia);exact NWIDTH. }
 assert (BASEREAD:getmem 32 LittleE 4 (lsearch_copy_arg2 s0 (s V_MEM32)) (8+s0 R_ESP)=binary_arg2 s0).
 { unfold lsearch_copy_arg2,lsearch_copy_arg1;rewrite !lsearch_stack_above by (clear;lia);exact NBASE. }
 assert (GOTREAD:getmem 32 LittleE 4 (lsearch_copy_arg3 s0 (s V_MEM32)) (msub 32 (s0 R_ESP) 32)=0xb4f9c).
 { unfold lsearch_copy_arg3,lsearch_copy_arg2,lsearch_copy_arg1;rewrite !lsearch_deep_saved_read by (clear;lia);exact GOT. }
 Time repeat array_segment_step.
 unfold lsearch_copy_site;split;[exact(proj2 SCAN)|];exists(s V_MEM32);split;[exact WORLD|].
 Time (psimpl;elimstore;psimpl).
 rewrite NP;rewrite (N.add_comm 1 (linear_count s0)).
 unfold lsearch_copy_arg1,lsearch_copy_arg2,lsearch_copy_arg3,linear_increment_memory in KEYREAD,WIDTHREAD,BASEREAD,GOTREAD,NWIDTH,NKEY,NBASE,GOT.
 rewrite ?NWIDTH,?NKEY,?NBASE,?GOT,?KEYREAD,?WIDTHREAD,?BASEREAD,?GOTREAD.
 unfold lsearch_copy_arg3,lsearch_copy_arg2,lsearch_copy_arg1,linear_increment_memory.
 split;[unfold linear_element;apply lsearch_insert_store|].
 repeat split;first[reflexivity|assumption].
Qed.
