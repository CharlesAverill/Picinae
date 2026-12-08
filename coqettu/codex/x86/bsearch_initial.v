(* Actual saves/setup, loop zero test, and the four-register ABI restoration. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import bsearch_i386 i386_array_search i386_array_segments bsearch_memory bsearch_world bsearch_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma bsearch_entry_segment:forall s0 order t,nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit false ((Addr 0x75073,s0)::t).
Proof.
 intros;repeat array_segment_step;unfold bsearch_m4,bsearch_m3,bsearch_m2,bsearch_m1;psimpl;repeat split;reflexivity.
Qed.
Lemma bsearch_setup_segment:forall s0 order s,bsearch_pre s0 ->
 s V_MEM32=bsearch_m4 s0 ->s R_ESP=msub 32 (s0 R_ESP) 28 ->s A_READ=s0 A_READ ->s A_WRITE=s0 A_WRITE ->s R_DF=s0 R_DF ->forall t,
 nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit false ((Addr 0x7507a,s)::t).
Proof.
 intros s0 order s PRE MEM SP RD WR DF t.
 pose proof (bsearch_initial_above s0 12 ltac:(clear;lia)) as COUNT.
 change (getmem 32 LittleE 4 (bsearch_m4 s0) (12+s0 R_ESP)=search_count s0) in COUNT.
 pose proof (bsearch_initial_above s0 16 ltac:(clear;lia)) as WIDTH.
 change (getmem 32 LittleE 4 (bsearch_m4 s0) (16+s0 R_ESP)=search_width s0) in WIDTH.
 repeat array_segment_step;unfold bsearch_loop;exists 0,(search_count s0);split;[apply binary_range_initial|].
 unfold bsearch_running;psimpl;elimstore;psimpl;split;[apply bsearch_initial_world;exact PRE|].
 unfold bsearch_registers;rewrite COUNT,WIDTH;repeat split;first[reflexivity|assumption].
Qed.
Lemma bsearch_loop_segment:forall s0 order s,bsearch_loop s0 order s ->forall t,
 nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit false ((Addr 0x75086,s)::t).
Proof.
 intros s0 order s (lo & count & RANGE & WORLD & (SP & BX & DI & RD & WR & DF)) t;repeat array_segment_step.
 - apply N.eqb_eq in BC;rewrite BC in *;unfold bsearch_empty;exists lo;split;[exact RANGE|].
   unfold bsearch_running,bsearch_registers;psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;unfold bsearch_nonempty;exists lo,count;split;[exact RANGE|];split;[clear - BC;lia|].
   unfold bsearch_running,bsearch_registers;psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
Qed.
Lemma bsearch_empty_segment:forall s0 order s,bsearch_empty s0 order s ->forall t,
 nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit false ((Addr 0x750bd,s)::t).
Proof.
 intros s0 order s (lo & RANGE & WORLD & (SP & BX & DI & RD & WR & DF)) t.
 pose proof (proj1 RANGE) as LIMIT;repeat array_segment_step;unfold bsearch_restore;exists lo,0;split;[clear - LIMIT;lia|];split.
 - left;split;[reflexivity|apply (binary_range_empty order (search_count s0) lo RANGE)].
 - psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
Qed.
Lemma bsearch_restore_segment:forall s0 order s,bsearch_pre s0 ->bsearch_restore s0 order s ->forall t,
 nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit false ((Addr 0x750bf,s)::t).
Proof.
 intros s0 order s PRE (lo & value & LIMIT & RESULT & WORLD & SP & BP & RD & WR & DF) t.
 pose proof (proj1 WORLD) as (SAVEDBP & SAVEDDI & SAVEDSI & SAVEDBX).
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND;repeat array_segment_step.
 unfold bsearch_post;exists lo,value;split;[exact LIMIT|];split;[exact RESULT|].
 psimpl;elimstore;psimpl;split;[exact WORLD|];split.
 - unfold cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite SAVEDBX,SAVEDSI,SAVEDDI,SAVEDBP,(N.mod_small _ _ BOUND);repeat split;first[reflexivity|assumption].
 - exact DF.
Qed.
