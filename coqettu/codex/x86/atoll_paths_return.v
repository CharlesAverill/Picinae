Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_strings i386_bits i386_abs64.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal64 i386_decimal_pair i386_decimal_pair_step atoll_i386 atoll_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma atoll_finish_segment:forall s0 s t1,decimal64_finish s0 s ->
 nextinv atoll_i386 (atoll_invs s0) atoll_exit false ((Addr 0x30dea,s)::t1).
Proof.
 intros s0 s t1 [(MEM & SP & RD & WR) (w & step & neg & k & OUTCOME & BP & ACC)].
 destruct ACC as (L & H & PAIR);destruct neg.
 - repeat x86_step. unfold decimal64_prepop,decimal64_frame;psimpl.
   split;[repeat split;first[reflexivity|assumption]|]. exists w,step,true,k.
   unfold decimal_result;split;[exact OUTCOME|]. split;[exact L|]. split;[exact H|exact PAIR].
 - repeat x86_step. unfold decimal64_prepop,decimal64_frame;psimpl.
   split;[repeat split;first[reflexivity|assumption]|]. exists w,step,false,k.
   split;[exact OUTCOME|]. unfold decimal_result;cbn beta iota.
   split;[apply msub_lt|]. split;[apply msub_lt|].
   unfold decimal_pair;psimpl.
   assert (TEST:negb (s R_ESI=?0)=(0<?s R_ESI)).
   { destruct (s R_ESI=?0) eqn:Z;destruct (0<?s R_ESI) eqn:P;try reflexivity;csimpl;lia. }
   rewrite TEST.
   replace (if 0<?s R_ESI then 1+s R_EDI else s R_EDI) with
    (s R_EDI+(if 0<?s R_ESI then 1 else 0)) by (destruct (0<?s R_ESI);clear;lia).
   transitivity (msub 64 0 (decimal_pair (s R_ESI) (s R_EDI))).
   + pose proof (decimal_pair_neg (s R_ESI) (s R_EDI) L H) as NEG.
     rewrite msub_mod_r in NEG by lia;unfold decimal_pair in NEG;exact NEG.
   + rewrite PAIR,decimal_negate_negative;reflexivity.
Qed.
Lemma atoll_pop_segment:forall s0 s (PRE0:decimal64_pre s0) t1,decimal64_prepop s0 s ->
 nextinv atoll_i386 (atoll_invs s0) atoll_exit false ((Addr 0x30df5,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(MEM & SP & RD & WR) (w & step & neg & k & OUTCOME & L & H & PAIR)].
 pose proof (proj1 PRE0 R_EBX 32 eq_refl) as BXB.
 pose proof (proj1 PRE0 R_ESI 32 eq_refl) as SIB.
 pose proof (proj1 PRE0 R_EDI 32 eq_refl) as DIB.
 pose proof (proj1 PRE0 R_EBP 32 eq_refl) as BPB.
 pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
 pose proof (save4_load_bx s0 None BXB) as BXLOAD.
 pose proof (save4_load_si s0 None SIB) as SILOAD.
 pose proof (save4_load_di s0 None DIB) as DILOAD.
 pose proof (save4_load_bp s0 None BPB) as BPLOAD.
 unfold save4_memory in BXLOAD,SILOAD,DILOAD,BPLOAD.
 repeat x86_step.
 unfold decimal64_post,cdecl_leaf_post,cdecl_leaf_frame,decimal64_reference;psimpl.
 rewrite BXLOAD,SILOAD,DILOAD,BPLOAD.
 try rewrite (N.mod_small (s0 R_ESP) (2^32) SPB).
 exists w,step,neg,k. split;[exact OUTCOME|]. split.
 - repeat split;first[reflexivity|assumption].
 - unfold decimal_pair in *;psimpl;exact PAIR.
Qed.
