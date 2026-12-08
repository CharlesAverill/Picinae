(* The actual memcpy call receives the original key, width and append address. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_memory_copy i386_byte_copy i386_deep_stack.
From Picinae.coqettu.codex.x86 Require Import i386_array_search lsearch_memory lsearch_world lsearch_support lsearch_insert_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_copy_arguments:forall s0 seed sc,lsearch_copy_frame s0 seed 64 sc ->
 cdecl_arg sc=linear_element s0 (linear_count s0) /\binary_arg2 sc=cdecl_arg s0 /\memory_copy_count sc=linear_width s0.
Proof.
 intros s0 seed sc (MEM & SP & BP & DI & BX & RD & WR & DF).
 unfold cdecl_arg at 1;unfold binary_arg2 at 1;unfold memory_copy_count;rewrite MEM,SP;psimpl.
 unfold lsearch_copy_memory,lsearch_copy_arg3,lsearch_copy_arg2,lsearch_copy_arg1.
 repeat split;rewrite ?deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small.
 - unfold linear_element;apply array_element_bound.
 - unfold cdecl_arg;apply getmem_bound.
 - unfold linear_width;apply getmem_bound.
Qed.
Lemma lsearch_child_stack_region:forall s0 depth len,depth<=72 ->len<=depth+24 ->
 msub 32 (msub 32 (s0 R_ESP) depth) (lsearch_window s0)+len<=96.
Proof.
 intros s0 depth len DEP LEN;unfold lsearch_window;rewrite stack_depth_difference,msub_sub by exact DEP.
 rewrite N.mod_small by (clear - DEP;lia);clear - DEP LEN;lia.
Qed.
Lemma lsearch_key_stack_disjoint:forall s0,lsearch_pre s0 ->~overlap 32 (lsearch_window s0) 96 (cdecl_arg s0) (linear_width s0).
Proof.
 intros s0 (_ & CS & KS & AS) (u & v & U & V & EQ);apply (KS v V).
 exists u,0;split;[exact U|];split;[clear;lia|rewrite N.add_0_r;exact EQ].
Qed.
Lemma lsearch_memcpy_pre:forall s0 seed sc,lsearch_pre s0 ->lsearch_insert_pre s0 ->models x86typctx sc ->lsearch_copy_frame s0 seed 64 sc ->memory_copy_pre sc.
Proof.
 intros s0 seed sc PRE (DF0 & DEST & DS & CK & DC) MDL F.
 pose proof (lsearch_copy_arguments s0 seed sc F) as (DA & SA & COUNT).
 destruct F as (MEM & SP & BP & DI & BX & RD & WR & DF).
 unfold memory_copy_pre;rewrite DA,SA,COUNT,SP;psimpl;split;[exact MDL|];split;[exact DF|];split.
 - eapply noverlap_shrink with (a1:=lsearch_window s0) (len1:=96);[apply lsearch_child_stack_region;clear;lia|exact DEST].
 - split;[|exact DS].
   eapply noverlap_shrink with (a1:=lsearch_window s0) (len1:=96).
   + apply lsearch_child_stack_region;clear;lia.
   + apply lsearch_key_stack_disjoint;exact PRE.
Qed.
