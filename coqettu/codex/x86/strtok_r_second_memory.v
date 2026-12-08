(* The second actual scanner call: original suffix and copied arguments. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_stack i386_stack4 i386_deep_stack i386_strings i386_binary_call i386_span_outer i386_span_stack i386_span_transport i386_accept_span.

From Picinae.coqettu.codex.x86 Require Import i386_token_span.
From Picinae.coqettu.codex.x86 Require Import strtok_r_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strtok_r_token s0 skip:=token_start (strtok_r_input s0) skip.
Definition strtok_r_second_m1 s0 m:=setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 24) (binary_arg2 s0).
Definition strtok_r_second_m2 s0 skip m:=setmem 32 LittleE 4 (strtok_r_second_m1 s0 m) (msub 32 (s0 R_ESP) 28) (strtok_r_token s0 skip).
Definition strtok_r_second_m3 s0 skip m:=setmem 32 LittleE 4 (strtok_r_second_m2 s0 skip m) (msub 32 (s0 R_ESP) 32) 0x764ea.
Definition strtok_r_second_frame s0 skip seed depth s:=
 s V_MEM32=strtok_r_second_m3 s0 skip seed /\s R_ESP=msub 32 (s0 R_ESP) depth /\
 s R_ESI=strtok_r_token s0 skip /\s R_EBX=0xb4f9c /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\
 s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Lemma strtok_r_second_frame_memory:forall s0 skip m,span_outer_memory_frame s0 m ->span_outer_memory_frame s0 (strtok_r_second_m3 s0 skip m).
Proof.
 intros;unfold strtok_r_second_m3,strtok_r_second_m2,strtok_r_second_m1;do 3 (apply span_outer_store_frame;[clear;lia|clear;lia|]);exact H.
Qed.
Lemma strtok_r_second_saved:forall s0 skip m,strtok_r_saved s0 m ->strtok_r_saved s0 (strtok_r_second_m3 s0 skip m).
Proof.
 intros s0 skip m SAVED;unfold strtok_r_saved in *;unfold strtok_r_second_m3,strtok_r_second_m2,strtok_r_second_m1;split;
 do 3 (rewrite deep_saved_word_frame by (clear;lia));tauto.
Qed.
Lemma strtok_r_second_args:forall s0 skip seed sc,strtok_r_second_frame s0 skip seed 32 sc ->
 cdecl_arg sc=strtok_r_token s0 skip /\binary_arg2 sc=binary_arg2 s0.
Proof.
 intros s0 skip seed sc (MEM & SP & SI & BX & DI & BP & RD & WR & DF).
 unfold cdecl_arg at 1;unfold binary_arg2 at 1;rewrite MEM,SP;psimpl.
 unfold strtok_r_second_m3,strtok_r_second_m2,strtok_r_second_m1;split;rewrite !deep_saved_word_frame by (clear;lia);
 rewrite getmem_setmem by (clear;lia);apply N.mod_small.
 - unfold strtok_r_token,token_start;apply N.mod_lt;discriminate.
 - unfold binary_arg2;apply getmem_bound.
Qed.
Lemma strtok_r_suffix_reads:forall s0 skip m,strtok_r_pre s0 ->strtok_r_input s0<>0 ->
 accept_span_stop (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip ->span_outer_memory_frame s0 m ->
 span_prefix_reads (s0 V_MEM32) m (strtok_r_token s0 skip).
Proof.
 intros s0 skip m PRE NZ SKIP FRAME;unfold strtok_r_token;apply token_suffix_reads.
 - apply (accept_span_nonzero _ _ _ _ (proj1 SKIP)).
 - exact (proj1 (strtok_r_seed_prefix_reads s0 m PRE NZ FRAME)).
Qed.
Lemma strtok_r_second_pre:forall s0 skip seed sc,strtok_r_pre s0 ->strtok_r_input s0<>0 ->
 accept_span_stop (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip ->
 span_outer_memory_frame s0 seed ->models x86typctx sc ->strtok_r_second_frame s0 skip seed 32 sc ->span_pre sc.
Proof.
 intros s0 skip seed sc PRE NZ SKIP FRAME MDL F;pose proof (strtok_r_second_args s0 skip seed sc F) as [P Q].
 pose proof (strtok_r_second_frame_memory s0 skip seed FRAME) as MF.
 pose proof (strtok_r_suffix_reads s0 skip (strtok_r_second_m3 s0 skip seed) PRE NZ SKIP MF) as INPUT.
 pose proof (proj2 (strtok_r_seed_prefix_reads s0 (strtok_r_second_m3 s0 skip seed) PRE NZ MF)) as DELIM.
 split;[exact MDL|];split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 F))))))))|];split.
 - intros k PREFIX;rewrite P,(proj1 F) in PREFIX.
   pose proof (span_prefix_transport_back _ _ _ k INPUT PREFIX) as ORIG.
   pose proof (token_prefix_concat (s0 V_MEM32) (strtok_r_input s0) skip k
    (accept_span_nonzero _ _ _ _ (proj1 SKIP)) ORIG) as FULL.
   pose proof (proj1 (proj2 ((proj2 (proj2 PRE)) NZ)) (skip+k) FULL) as SAFE.
   unfold span_input_avoids,span_window;rewrite P,(proj1 (proj2 F));psimpl.
   eapply descending_stack_subregion with (total:=144);[clear;lia|clear;lia|].
   apply strtok_r_protected_shrink in SAFE.
   unfold strtok_r_token,token_start;rewrite <-overlap_mod_r,mp2_add_l.
   rewrite <-N.add_assoc;rewrite overlap_mod_r;exact SAFE.
 - intros r PREFIX;rewrite Q,(proj1 F) in PREFIX.
   pose proof (span_prefix_transport_back _ _ _ r DELIM PREFIX) as ORIG.
   unfold span_input_avoids,span_window;rewrite Q,(proj1 (proj2 F));psimpl.
   eapply descending_stack_subregion with (total:=144);[clear;lia|clear;lia|].
   exact (proj2 (proj2 ((proj2 (proj2 PRE)) NZ)) r ORIG).
Qed.
