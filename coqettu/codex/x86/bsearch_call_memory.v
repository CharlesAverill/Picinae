(* Actual callback stack words, callee precondition and ABI return transport. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_stack4 i386_deep_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_array_search i386_array_callback bsearch_memory bsearch_world bsearch_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma bsearch_call_world:forall s0 lo count seed,bsearch_pre s0 ->bsearch_world s0 lo seed ->
 bsearch_world s0 lo (bsearch_call_memory s0 (lo+count/2) seed).
Proof.
 intros;unfold bsearch_call_memory,bsearch_push2,bsearch_push1.
 do 3 (apply bsearch_stack_store_world;[exact H|clear;lia|clear;lia|]);exact H0.
Qed.
Lemma bsearch_callee_arguments:forall s0 lo count seed sc,bsearch_call_frame s0 lo count seed 48 sc ->
 cdecl_arg sc=cdecl_arg s0 /\binary_arg2 sc=search_element s0 (lo+count/2).
Proof.
 intros s0 lo count seed sc (MEM & (SP & BX & DI & RD & WR & DF) & SI & BP).
 unfold cdecl_arg at 1;unfold binary_arg2 at 1;rewrite MEM,SP;psimpl.
 unfold bsearch_call_memory,bsearch_push2,bsearch_push1;split;rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small.
 - unfold cdecl_arg;apply getmem_bound.
 - unfold search_element;apply array_element_bound.
Qed.
Lemma bsearch_callee_pre:forall s0 order lo count seed sc,bsearch_pre s0 ->
 binary_range order (search_count s0) lo count ->0<count ->bsearch_world s0 lo seed ->models x86typctx sc ->bsearch_call_frame s0 lo count seed 48 sc ->
 comparator_entry_pre (cdecl_arg s0) (search_element s0) (search_count s0) (bsearch_data s0) (lo+count/2) sc.
Proof.
 intros s0 order lo count seed sc PRE RANGE POS WORLD MDL F.
 pose proof (binary_midpoint count POS) as MID;pose proof (proj1 RANGE) as LIMIT.
 pose proof (bsearch_callee_arguments s0 lo count seed sc F) as [KEY ELEMENT].
 split;[clear - MID LIMIT;lia|];split;[exact MDL|];split;[exact KEY|];split;[exact ELEMENT|].
 rewrite (proj1 F);apply (proj2 (proj2 (bsearch_call_world s0 lo count seed PRE WORLD)));clear - LIMIT POS;lia.
Qed.
Lemma bsearch_call_address:forall s0 i seed,getmem 32 LittleE 4 (bsearch_call_memory s0 i seed) (msub 32 (s0 R_ESP) 48)=0x750a5.
Proof. intros;unfold bsearch_call_memory;rewrite getmem_setmem by (clear;lia);reflexivity. Qed.
Lemma bsearch_callback_return:forall s0 order lo count seed sc m value x sr,
 bsearch_pre s0 ->binary_range order (search_count s0) lo count ->0<count ->bsearch_world s0 lo seed ->
 bsearch_call_frame s0 lo count seed 48 sc ->bsearch_data s0 m ->bsearch_callback_protected s0 (sc V_MEM32) m ->
 getmem 32 LittleE 4 m (sc R_ESP)=getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP) ->
 cdecl_returned (sc[V_MEM32:=m]) value x sr ->sr R_DF=sc R_DF ->comparison_word (order (lo+count/2)) value ->
 x=Addr 0x750a5 /\bsearch_compared s0 order sr.
Proof.
 intros s0 order lo count seed sc m value x sr PRE RANGE POS WORLD F DATA PROTECT RA RETURN DF CMP.
 assert (CALLWORLD:bsearch_world s0 lo (sc V_MEM32)) by (rewrite (proj1 F);apply bsearch_call_world;assumption).
 pose proof (bsearch_callback_world s0 lo (sc V_MEM32) m CALLWORLD PROTECT DATA) as NEWORLD.
 destruct F as (MEM & (SP & BX & DI & RD & WR & RDF) & SI & BP).
 unfold cdecl_returned in RETURN;psimpl in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 assert (TARGET:x=Addr 0x750a5).
 { rewrite RA,MEM,SP,bsearch_call_address in PC;exact PC. }
 split;[exact TARGET|];unfold bsearch_compared;exists lo,count,value;split;[exact RANGE|];split;[exact POS|];split.
 - unfold bsearch_running,bsearch_registers;rewrite MEMORY,ESP,EBX,EDI,READ,WRITE,SP,BX,DI,RD,WR;psimpl.
   split;[exact NEWORLD|];repeat split;first[reflexivity|rewrite DF;exact RDF].
 - rewrite ESI,EBP,SI,BP,AX;exact (conj eq_refl (conj eq_refl (conj eq_refl CMP))).
Qed.
