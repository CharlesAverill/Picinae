(* Memset of the local table: actual callee arguments and enclosing-frame transport. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory i386_deep_stack memset_support.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strcspn_fill_entry s0 sc:=span_frame s0 64 sc /\sc R_ESI=binary_arg2 s0 /\cdecl_arg sc=span_table s0 /\
 memset_char sc=0 /\memset_count sc=32 /\getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP)=0x3f48c.
Lemma span_table_saved_avoids:forall s0 depth,depth=4 \/depth=8 ->~overlap 32 (span_table s0) 32 (msub 32 (s0 R_ESP) depth) 4.
Proof.
 intros s0 depth [E|E];subst depth;apply sep_noverlap;left;unfold span_table;rewrite stack_depth_difference;vm_compute;discriminate.
Qed.
Lemma span_table_frame_transport:forall s0 m0 m1,span_memory_frame s0 m0 ->memory_region_frame m0 m1 (span_table s0) 32 ->span_memory_frame s0 m1.
Proof.
 intros s0 m0 m1 OLD FRAME a len NO;rewrite FRAME;[apply OLD;exact NO|].
 eapply noverlap_shrink;[apply span_table_subregion|exact NO].
Qed.
Lemma span_table_saved_transport:forall s0 m0 m1,span_saved s0 m0 ->memory_region_frame m0 m1 (span_table s0) 32 ->span_saved s0 m1.
Proof.
 intros s0 m0 m1 [SI BX] FRAME;unfold span_saved;rewrite !FRAME by (apply span_table_saved_avoids;tauto);exact (conj SI BX).
Qed.
Lemma strcspn_fill_pre:forall s0 sc,models x86typctx sc ->strcspn_fill_entry s0 sc ->memset_pre sc.
Proof.
 intros s0 sc MDL ((MF & SAVED & SP & DI & BP & RD & WR & DF) & SI & P & C & N & RA).
 unfold memset_pre;rewrite P,N;split;[exact MDL|]. split;[exact DF|].
 rewrite SP;unfold span_table;apply sep_noverlap;left;rewrite stack_depth_difference;vm_compute;discriminate.
Qed.
Lemma strcspn_fill_memory:forall s0 sc m,strcspn_fill_entry s0 sc ->memset_result sc m ->
 span_memory_frame s0 m /\span_saved s0 m /\byte_set_rep m (span_table s0) (fun _=>False).
Proof.
 intros s0 sc m ((MF & SAVED & SP & DI & BP & RD & WR & DF) & SI & P & C & N & RA) [ZERO FRAME].
 assert (SEED:memset_seed sc=sc V_MEM32) by (unfold memset_seed;rewrite N;reflexivity).
 rewrite SEED,P,N in FRAME;rewrite P,C,N in ZERO.
 split;[exact (span_table_frame_transport s0 (sc V_MEM32) m MF FRAME)|].
 split;[exact (span_table_saved_transport s0 (sc V_MEM32) m SAVED FRAME)|].
 apply byte_set_zero_rep;exact ZERO.
Qed.
Lemma strcspn_fill_return:forall s0 sc sr value x se,strcspn_fill_entry s0 sc ->memset_result sc (sr V_MEM32) ->
 cdecl_returned (sc[V_MEM32:=sr V_MEM32]) value x se ->se R_DF=0 ->
 x=Addr 0x3f48c /\strcspn_filled s0 se.
Proof.
 intros s0 sc sr value x se F RESULT RETURN DF.
 destruct (strcspn_fill_memory s0 sc (sr V_MEM32) F RESULT) as (MF & SAVED & EMPTY).
 destruct F as ((OLD & OSAVE & SP & DI & BP & RD & WR & CDF) & SI & P & C & N & RA).
 unfold cdecl_returned in RETURN;simpl_stores in RETURN.
 destruct RETURN as (PC & AX & ESP & MM & EBX & ESI & EDI & EBP & READ & WRITE).
 assert (KEEP:getmem 32 LittleE 4 (sr V_MEM32) (sc R_ESP)=0x3f48c).
 { destruct RESULT as [ZERO FRAME].
   assert (SEED:memset_seed sc=sc V_MEM32) by (unfold memset_seed;rewrite N;reflexivity).
   rewrite SEED,P,N in FRAME;rewrite FRAME;[exact RA|].
   rewrite SP;unfold span_table;apply sep_noverlap;left;rewrite stack_depth_difference;vm_compute;discriminate. }
 rewrite KEEP in PC;split;[exact PC|]. unfold strcspn_filled,span_frame;rewrite MM,ESP,ESI,EDI,EBP,READ,WRITE,SP,SI,DI,BP,RD,WR;psimpl.
 split.
 - split;[exact MF|]. split;[exact SAVED|]. repeat split;first[assumption|reflexivity].
 - exact (conj eq_refl EMPTY).
Qed.
