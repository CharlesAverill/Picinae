Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_bits.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal32 i386_decimal_tests atoi_i386 atoi_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma atoi_finish_segment:forall s0 s t1,decimal32_finish s0 s ->
 nextinv atoi_i386 (atoi_invs s0) atoi_exit false ((Addr 0x3ecd5,s)::t1).
Proof.
 intros s0 s t1 [(MEM & SP & SI & DI & BP & RD & WR) (w & step & neg & k & OUTCOME & BX & AX)].
 destruct neg.
 - repeat x86_step. unfold decimal32_prepop,decimal32_frame;psimpl.
   split;[repeat split;first[reflexivity|assumption]|]. exists w,step,true,k.
   unfold decimal_result;split;first[reflexivity|assumption].
 - repeat x86_step. unfold decimal32_prepop,decimal32_frame;psimpl.
   split;[repeat split;first[reflexivity|assumption]|]. exists w,step,false,k.
   split;[exact OUTCOME|]. unfold decimal_result;cbn beta iota.
   try rewrite decimal_negate_negative;reflexivity.
Qed.
Lemma atoi_pop_segment:forall s0 s (PRE0:decimal32_pre s0) t1,decimal32_prepop s0 s ->
 nextinv atoi_i386 (atoi_invs s0) atoi_exit false ((Addr 0x3ecdb,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(MEM & SP & SI & DI & BP & RD & WR) (w & step & neg & k & OUTCOME & AX)].
 pose proof (proj1 PRE0 R_EBX 32 eq_refl) as BXB.
 pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
 repeat x86_step. unfold decimal32_post,cdecl_leaf_post,cdecl_leaf_frame,save_ebx_reference;psimpl.
 rewrite saved_ebx_load by exact BXB. try rewrite (N.mod_small (s0 R_ESP) (2^32) SPB).
 exists w,step,neg,k. split;[exact OUTCOME|]. repeat split;first[reflexivity|assumption].
Qed.
