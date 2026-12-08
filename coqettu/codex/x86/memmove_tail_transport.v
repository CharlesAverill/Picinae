(* The tail jump uses the caller's original stack, with no synthetic CALL. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_memory_copy memcpy_support.
From Picinae.coqettu.codex.x86 Require Import i386_forward_copy i386_memory_move memmove_support.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Lemma memmove_tail_inputs:forall s0 sc,memmove_entry_frame s0 sc ->
 cdecl_arg sc=cdecl_arg s0 /\binary_arg2 sc=binary_arg2 s0 /\memory_copy_count sc=memory_copy_count s0.
Proof.
 intros s0 sc(MEM & SP & BX & SI & DI & BP & RD & WR & DF);unfold cdecl_arg,binary_arg2,memory_copy_count;rewrite MEM,SP;repeat split;reflexivity.
Qed.
Lemma memmove_tail_pre:forall s0 sc,memory_move_pre s0 ->memmove_entry_frame s0 sc ->models x86typctx sc ->
 memory_copy_count s0<=msub 32(cdecl_arg s0)(binary_arg2 s0) ->forward_copy_pre sc.
Proof.
 intros s0 sc(_ & DF & DEST & SOURCE & BOUNDS)F MDL SAFE;pose proof(memmove_tail_inputs s0 sc F)as(CP & CQ & CN).
 destruct F as(MEM & SP & BX & SI & DI & BP & RD & WR & CDF).
 unfold forward_copy_pre;rewrite CP,CQ,CN,SP;exact(conj MDL(conj CDF(conj DEST(conj SOURCE SAFE)))).
Qed.
Lemma memmove_tail_copy_memory:forall s0 sc,memmove_entry_frame s0 sc ->
 memory_copy_memory sc(memory_copy_count sc)=memory_copy_memory s0(memory_copy_count s0).
Proof.
 intros s0 sc F;pose proof(memmove_tail_inputs s0 sc F)as(CP & CQ & CN).
 destruct F as(MEM & SP & BX & SI & DI & BP & RD & WR & DF).
 unfold memory_copy_memory,save_si_di_memory;rewrite CP,CQ,CN,MEM,SP,SI,DI;reflexivity.
Qed.
Lemma memmove_tail_post:forall s0 sc sr,memmove_entry_frame s0 sc ->
 memory_copy_count s0<=msub 32(cdecl_arg s0)(binary_arg2 s0) ->memcpy_post sc sr ->memmove_post s0 sr.
Proof.
 intros s0 sc sr F SAFE POST;pose proof(memmove_tail_inputs s0 sc F)as(CP & CQ & CN).
 pose proof(memmove_tail_copy_memory s0 sc F)as MM.
 destruct F as(MEM & SP & BX & SI & DI & BP & RD & WR & DF).
 unfold memcpy_post,cdecl_leaf_post,cdecl_leaf_frame,memory_copy_reference in POST;psimpl in POST.
 destruct POST as[(AX & RMEM & RSP & RBX & RSI & RDI & RBP & READ & WRITE)RDF].
 unfold memmove_post,cdecl_leaf_post,cdecl_leaf_frame,memory_move_reference;psimpl.
 unfold memory_move_memory;rewrite(proj2(N.leb_le _ _)SAFE).
 rewrite AX,CP,RMEM,MM,RSP,SP,RBX,BX,RSI,SI,RDI,DI,RBP,BP,READ,RD,WRITE,WR.
 repeat split;first[reflexivity|exact RDF].
Qed.
