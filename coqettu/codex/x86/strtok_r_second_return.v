(* Second scanner's original token stop, saved words and actual return word. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_accept_span i386_span_outer i386_common i386_calls i386_memory i386_string_span i386_span_transport i386_span_stack i386_span_outer i386_binary_call.

From Picinae.coqettu.codex.x86 Require Import i386_token_span.
From Picinae.coqettu.codex.x86 Require Import strtok_r_memory strtok_r_second_memory strtok_r_result strtok_r_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strtok_r_original_token:forall s0 skip seed sc k,strtok_r_pre s0 ->strtok_r_input s0<>0 ->
 accept_span_stop (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip ->
 getmem 32 LittleE 1 (s0 V_MEM32) (strtok_r_input s0+skip)<>0 ->span_outer_memory_frame s0 seed ->
 strtok_r_second_frame s0 skip seed 32 sc ->string_span_stop (sc V_MEM32) (cdecl_arg sc) (binary_arg2 sc) k ->
 token_span (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip k.
Proof.
 intros s0 skip seed sc k PRE NZ SKIP BYTE FRAME F STOP;pose proof (strtok_r_second_args s0 skip seed sc F) as [P Q];rewrite P,Q,(proj1 F) in STOP.
 split;[exact SKIP|];split;[exact BYTE|].
 pose proof (strtok_r_second_frame_memory s0 skip seed FRAME) as MF.
 pose proof (strtok_r_suffix_reads s0 skip (strtok_r_second_m3 s0 skip seed) PRE NZ SKIP MF) as INPUT.
 pose proof (proj2 (strtok_r_seed_prefix_reads s0 (strtok_r_second_m3 s0 skip seed) PRE NZ MF)) as DELIM.
 apply (span_stop_transport _ _ _ _ k INPUT DELIM STOP).
Qed.
Lemma strtok_r_second_child_saved:forall s0 skip seed sc m,strtok_r_saved s0 seed ->
 strtok_r_second_frame s0 skip seed 32 sc ->span_memory_frame sc m ->strtok_r_saved s0 m.
Proof.
 intros s0 skip seed sc m SAVED (MEM & SP & SI & BX & DI & BP & RD & WR & DF) MF.
 pose proof (strtok_r_second_saved s0 skip seed SAVED) as [SAVEDSI SAVEDBX];unfold strtok_r_saved;split.
 - assert (ADDR:msub 32 (s0 R_ESP) 4=(28+sc R_ESP) mod 2^32) by (rewrite SP;psimpl;reflexivity).
   rewrite ADDR,getmem_mod_l;unfold span_memory_frame,span_window in MF;rewrite MF by (apply span_outer_above_avoids;clear;lia).
   rewrite MEM,SP;psimpl;exact SAVEDSI.
 - assert (ADDR:msub 32 (s0 R_ESP) 8=(24+sc R_ESP) mod 2^32) by (rewrite SP;psimpl;reflexivity).
   rewrite ADDR,getmem_mod_l;unfold span_memory_frame,span_window in MF;rewrite MF by (apply span_outer_above_avoids;clear;lia).
   rewrite MEM,SP;psimpl;exact SAVEDBX.
Qed.
Lemma strtok_r_second_call_return:forall s0 skip seed sc m k x se,span_outer_memory_frame s0 seed ->strtok_r_saved s0 seed ->
 strtok_r_second_frame s0 skip seed 32 sc ->span_memory_frame sc m ->
 cdecl_returned (sc[V_MEM32:=m]) k x se ->se R_DF=0 ->x=Addr 0x764ea /\strtok_r_after_frame s0 (strtok_r_token s0 skip) 28 se /\se R_EAX=k.
Proof.
 intros s0 skip seed sc m k x se FRAME SS F MF RETURN RDF.
 assert (SEED:span_outer_memory_frame s0 (sc V_MEM32)) by (rewrite (proj1 F);apply strtok_r_second_frame_memory;exact FRAME).
 pose proof (span_outer_compose_frame s0 sc m (proj1 (proj2 F)) SEED MF) as OUTER.
 pose proof (strtok_r_second_child_saved s0 skip seed sc m SS F MF) as SAVED.
 pose proof (span_above_read sc m 0 MF ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA.
 destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF);unfold cdecl_returned in RETURN;psimpl in RETURN;rewrite RA,MEM,SP,SI,BX,DI,BP,RD,WR in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE);unfold strtok_r_second_m3 in PC;rewrite getmem_setmem in PC by (clear;lia);split;[exact PC|];split;[|exact AX].
 unfold strtok_r_after_frame;rewrite MEMORY,ESP,ESI,EBX,EDI,EBP,READ,WRITE;psimpl;split;[exact OUTER|];split;[exact SAVED|];repeat split;first[exact RDF|reflexivity].
Qed.
