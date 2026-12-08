(* Signed comparator result branches execute to the binary interval cuts. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_signed.
From Picinae.coqettu.codex.x86 Require Import bsearch_i386 i386_array_search i386_array_callback i386_array_segments bsearch_memory bsearch_world bsearch_support.
From Stdlib Require Import NArith ZArith Lia.
Import X86Notations.
Open Scope N.
Lemma array_comparison_flags:forall ord value,comparison_word ord value ->
 slt 32 value 0=(match ord with Lt=>true|_=>false end) /\(value=?0)=(match ord with Eq=>true|_=>false end).
Proof.
 intros ord value CMP;pose proof (comparison_word_bound ord value CMP) as BOUND.
 unfold slt;rewrite toZ_0_r,(word32_signed_case value BOUND).
 destruct ord;unfold comparison_word in CMP;destruct (value <? 2^31) eqn:SIGN;
 csimpl;rewrite ?Z.ltb_lt,?Z.ltb_ge in *;clear - CMP SIGN;lia.
Qed.
Lemma bsearch_left_segment:forall s0 order s,bsearch_left s0 order s ->forall t,
 nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit false ((Addr 0x75084,s)::t).
Proof.
 intros s0 order s (lo & count & RANGE & (WORLD & (SP & BX & DI & RD & WR & DF)) & SI) t.
 repeat array_segment_step;unfold bsearch_loop;exists lo,(count/2);split;[exact RANGE|].
 unfold bsearch_running,bsearch_registers;psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
Qed.
Lemma bsearch_compared_segment:forall s0 order s,key_ordered order (search_count s0) ->bsearch_compared s0 order s ->forall t,
 nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit false ((Addr 0x750a5,s)::t).
Proof.
 intros s0 order s SORT (lo & count & value & RANGE & POS & (WORLD & (SP & BX & DI & RD & WR & DF)) & SI & BP & AX & CMP) t.
 pose proof (array_comparison_flags _ _ CMP) as [SIGN ZERO].
 destruct (order (lo+count/2)) eqn:ORD;cbn in SIGN,ZERO.
 - unfold comparison_word in CMP;rewrite CMP in *.
   repeat array_segment_step.
   all: try (vm_compute in BC;discriminate).
   unfold bsearch_restore;exists lo,(search_element s0 (lo+count/2));split;[pose proof (proj1 RANGE);clear - H;lia|];split.
   + unfold search_element;apply binary_range_hit with (lo:=lo) (count:=count);assumption.
   + psimpl;elimstore;psimpl;split;[exact WORLD|];repeat split;first[reflexivity|assumption].
 - repeat array_segment_step.
   all: try (rewrite N.land_diag in BC;rewrite SIGN in BC;discriminate).
   unfold bsearch_left;exists lo,count;split;[apply binary_range_left;assumption|].
   unfold bsearch_running,bsearch_registers;psimpl;elimstore;psimpl;split;[split;[exact WORLD|];repeat split;first[reflexivity|assumption]|];repeat split;first[reflexivity|assumption].
 - repeat array_segment_step.
   all: try (rewrite N.land_diag in BC;rewrite SIGN in BC;discriminate).
   all: try (rewrite N.land_diag in BC0;rewrite ZERO in BC0;discriminate).
   unfold bsearch_right;exists lo,count;split;[apply binary_range_right;assumption|];split;[exact POS|].
   unfold bsearch_running,bsearch_registers;psimpl;elimstore;psimpl;split;[split;[exact WORLD|];repeat split;first[reflexivity|assumption]|];repeat split;first[reflexivity|assumption].
Qed.
