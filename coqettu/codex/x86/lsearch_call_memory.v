(* Actual comparator argument words and ABI return transport. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_deep_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_array_search i386_array_callback i386_linear_search lsearch_memory lsearch_world lsearch_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_call_world:forall s0 k seed,lsearch_pre s0 ->lsearch_world s0 seed ->lsearch_world s0 (lsearch_call_memory s0 k seed).
Proof.
 intros;unfold lsearch_call_memory,lsearch_push2,lsearch_push1.
 do 3 (apply lsearch_stack_store_world;[exact H|clear;lia|clear;lia|]);exact H0.
Qed.
Lemma lsearch_callee_arguments:forall s0 k seed sc,lsearch_call_frame s0 k seed 64 sc ->
 cdecl_arg sc=cdecl_arg s0 /\binary_arg2 sc=linear_element s0 k.
Proof.
 intros s0 k seed sc (MEM & (SP & BP & DI & BX & RD & WR & DF) & SI).
 unfold cdecl_arg at 1;unfold binary_arg2 at 1;rewrite MEM,SP;psimpl.
 unfold lsearch_call_memory,lsearch_push2,lsearch_push1;split;rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small.
 - unfold cdecl_arg;apply getmem_bound.
 - unfold linear_element;apply array_element_bound.
Qed.
Lemma lsearch_callee_pre:forall s0 k seed sc,lsearch_pre s0 ->k<linear_count s0 ->lsearch_world s0 seed ->models x86typctx sc ->lsearch_call_frame s0 k seed 64 sc ->
 comparator_entry_pre (cdecl_arg s0) (linear_element s0) (linear_count s0) (linear_original_data s0) k sc.
Proof.
 intros s0 k seed sc PRE LT WORLD MDL F.
 pose proof (lsearch_callee_arguments s0 k seed sc F) as [KEY ELEMENT].
 split;[exact LT|];split;[exact MDL|];split;[exact KEY|];split;[exact ELEMENT|].
 rewrite (proj1 F);exact (proj2(proj2(proj2(lsearch_call_world s0 k seed PRE WORLD)))).
Qed.
Lemma lsearch_call_address:forall s0 k seed,getmem 32 LittleE 4 (lsearch_call_memory s0 k seed) (msub 32 (s0 R_ESP) 64)=0x6e10c.
Proof. intros;unfold lsearch_call_memory;rewrite getmem_setmem by (clear;lia);reflexivity. Qed.
Lemma lsearch_callback_return:forall s0 order k seed sc m value x sr,
 lsearch_pre s0 ->linear_scan order (linear_count s0) k ->k<linear_count s0 ->lsearch_world s0 seed ->
 lsearch_call_frame s0 k seed 64 sc ->linear_original_data s0 m ->lsearch_callback_protected s0 (sc V_MEM32) m ->
 getmem 32 LittleE 4 m (sc R_ESP)=getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP) ->
 cdecl_returned (sc[V_MEM32:=m]) value x sr ->sr R_DF=sc R_DF ->comparison_word (order k) value ->
 x=Addr 0x6e10c /\lsearch_compared s0 order sr.
Proof.
 intros s0 order k seed sc m value x sr PRE SCAN LT WORLD F DATA PROTECT RA RETURN DF CMP.
 assert (CALLWORLD:lsearch_world s0 (sc V_MEM32)) by (rewrite (proj1 F);apply lsearch_call_world;assumption).
 pose proof (lsearch_callback_world s0 (sc V_MEM32) m CALLWORLD PROTECT DATA) as NEWORLD.
 destruct F as (MEM & (SP & BP & DI & BX & RD & WR & RDF) & SI).
 unfold cdecl_returned in RETURN;psimpl in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 assert (TARGET:x=Addr 0x6e10c) by (rewrite RA,MEM,SP,lsearch_call_address in PC;exact PC).
 split;[exact TARGET|];unfold lsearch_compared;exists k,value;split;[exact SCAN|];split;[exact LT|];split.
 - unfold lsearch_running,lsearch_registers;rewrite MEMORY,ESP,EBX,EBP,EDI,READ,WRITE,SP,BX,BP,DI,RD,WR;psimpl.
   split;[exact NEWORLD|];repeat split;first[reflexivity|rewrite DF;exact RDF].
 - rewrite ESI,SI,AX;exact(conj eq_refl (conj eq_refl CMP)).
Qed.
