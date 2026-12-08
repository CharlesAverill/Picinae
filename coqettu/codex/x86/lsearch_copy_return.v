(* Transport the checked memcpy ABI return to the caller's post-call cut. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call i386_memory_copy.
From Picinae.coqettu.codex.x86 Require Import i386_array_search i386_array_segments lsearch_i386 i386_linear_search lsearch_memory lsearch_world lsearch_support lsearch_copy_memory lsearch_copy_result.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_copy_return_address:forall s0 seed,getmem 32 LittleE 4 (lsearch_copy_memory s0 seed) (msub 32 (s0 R_ESP) 64)=0x6e140.
Proof. intros;unfold lsearch_copy_memory;rewrite getmem_setmem by (clear;lia);reflexivity. Qed.
Lemma lsearch_memcpy_return:forall s0 order seed sc x sr,lsearch_pre s0 ->lsearch_insert_pre s0 ->
 linear_prefix order (linear_count s0) ->lsearch_world s0 seed ->models x86typctx sc ->lsearch_copy_frame s0 seed 64 sc ->
 cdecl_returned (memory_copy_reference sc) (cdecl_arg sc) x sr ->sr R_DF=0 ->
 x=Addr 0x6e140 /\lsearch_after_copy s0 order sr.
Proof.
 intros s0 order seed sc x sr PRE INSERT PREFIX WORLD MDL F RETURN DF.
 pose proof(lsearch_memcpy_pre s0 seed sc PRE INSERT MDL F) as CPRE.
 pose proof(lsearch_copy_arguments s0 seed sc F) as [DA [SA COUNT]].
 pose proof(lsearch_memcpy_final s0 seed sc PRE INSERT WORLD F) as FINAL.
 pose proof(memory_copy_return_address sc CPRE) as RA.
 destruct F as (MEM & SP & BP & DI & BX & RD & WR & CDF).
 unfold cdecl_returned,memory_copy_reference in RETURN;psimpl in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 assert(TARGET:x=Addr 0x6e140).
 { rewrite RA,MEM,SP,lsearch_copy_return_address in PC;exact PC. }
 split;[exact TARGET|];unfold lsearch_after_copy;exists(linear_element s0 (linear_count s0));split.
 - right;split;[exact PREFIX|];split;[reflexivity|];exists seed,sc;split;[exact WORLD|];split.
   + unfold lsearch_copy_frame;repeat split;assumption || reflexivity.
   + split;[exact CPRE|];rewrite MEMORY,COUNT;reflexivity.
 - rewrite MEMORY,COUNT;split;[exact FINAL|];rewrite AX,DA,ESP,SP,EBP,BP,EDI,DI,READ,RD,WRITE,WR;psimpl.
   repeat split;first[reflexivity|rewrite DF;exact(eq_sym(proj1 INSERT))].
Qed.
Lemma lsearch_after_copy_segment:forall s0 order s,lsearch_after_copy s0 order s ->forall t,
 nextinv' lsearch_i386.lsearch_i386 (lsearch_invs s0 order) lsearch_exit false ((Addr 0x6e140,s)::t).
Proof.
 intros s0 order s (value & EFFECTS & FINAL & AX & SP & BP & DI & RD & WR & DF) t.
 repeat i386_array_segments.array_segment_step;unfold lsearch_restore;exists value;split;[exact EFFECTS|];split;[exact FINAL|].
 psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
