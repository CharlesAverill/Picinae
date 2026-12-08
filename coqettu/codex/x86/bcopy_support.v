(* Linked actual PIC and memcpy calls, exact wrapper cut states. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_unary_call i386_calls i386_binary_call i386_memory_copy i386_memory_move memcpy_i386 memmove_i386 memmove_support memmove_proof pc_thunk_bx_i386 i386_zero_call.
From Picinae.coqettu.codex.x86 Require Import i386_memory_move_call bcopy_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition bcopy_linked:=updateall2 bcopy_i386 (updateall2 pc_thunk_bx_i386 memmove_linked).
Lemma bcopy_linked_caller:prog_subset bcopy_i386 bcopy_linked.
Proof.
 intros s a insn H;unfold bcopy_linked,updateall2,updateall,bcopy_i386,pc_thunk_bx_i386,memmove_linked,memmove_i386,memcpy_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma bcopy_linked_memmove:prog_subset memmove_linked bcopy_linked.
Proof. intros s a insn H;unfold bcopy_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma bcopy_linked_thunk:prog_subset pc_thunk_bx_i386 bcopy_linked.
Proof.
 intros s a insn H;unfold bcopy_linked,updateall2,updateall,pc_thunk_bx_i386,memcpy_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma bcopy_linked_welltyped:welltyped_prog x86typctx bcopy_linked.
Proof.
 intros s a;unfold bcopy_linked,updateall2,updateall.
 destruct (memmove_linked s a) as [[sz q]|] eqn:M.
 - pose proof (memmove_linked_welltyped s a) as WT;rewrite M in WT;exact WT.
 - destruct (pc_thunk_bx_i386 s a) as [[sz q]|] eqn:T.
   + pose proof (pc_thunk_bx_i386.welltyped s a) as WT;rewrite T in WT;exact WT.
   + apply bcopy_i386.welltyped.
Qed.
Definition bcopy_post s0 s:=cdecl_leaf_post (bcopy_reference s0) (binary_arg2 s0) s /\s R_DF=0.
Definition bcopy_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x75d42=>Some (s=s0)
 |0x75d43=>Some (bcopy_frame s0 (unary_m1 s0) 4 s)
 |0x75d48=>Some (bcopy_frame s0 (bcopy_m2 s0) 4 s /\s R_EBX=0x75d48)
 |0x75d5d=>Some (bcopy_frame s0 (bcopy_m5 s0) 28 s /\s R_EBX=0xb4f9c)
 |0x75d62=>Some (bcopy_frame s0 (bcopy_endmem s0) 28 s /\s R_EBX=0xb4f9c /\s R_EAX=binary_arg2 s0)
 |0x75d66=>Some (bcopy_post s0 s)
 |_=>None end|_=>None end.
Definition bcopy_exit:=at_address 0x75d66.
Lemma bcopy_memmove_supported:forall sc,code_supported memmove_linked(memmove_invs sc)memmove_exit.
Proof.
 intros sc [|[[a|i]s]t] NO;try(split;reflexivity).
 unfold memmove_linked,updateall2,updateall,memmove_i386,memcpy_i386,memmove_invs,memmove_exit,at_address in *.
 destruct a as[|a];[split;reflexivity|];repeat(destruct a as[a|a|];cbn in *;try(split;reflexivity);try discriminate).
Qed.
Lemma bcopy_memmove_disjoint:forall s0 a s t,memmove_linked s a<>None ->
 bcopy_invs s0((Addr a,s)::t)=None /\bcopy_exit((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold memmove_linked,updateall2,updateall,memmove_i386,memcpy_i386,bcopy_invs,bcopy_exit,at_address in *.
 destruct a as[|a];[contradiction|];repeat(destruct a as[a|a|];cbn in *;try(split;reflexivity);try contradiction).
Qed.
Lemma bcopy_callee_return:forall s0 sc x se,bcopy_pre s0 ->bcopy_frame s0 (bcopy_entry s0) 32 sc ->sc R_EBX=0xb4f9c ->
 cdecl_returned (memory_move_reference sc) (cdecl_arg sc) x se ->se R_DF=0 ->
 x=Addr (getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP)) ->
 x=Addr 0x75d62 /\bcopy_frame s0 (bcopy_endmem s0) 28 se /\se R_EBX=0xb4f9c /\se R_EAX=binary_arg2 s0.
Proof.
 intros s0 sc x se PRE F BX RETURN DF ADDRESS.
 pose proof (bcopy_callee_endmem s0 sc PRE F) as MM.
 pose proof (bcopy_callee_args s0 sc F) as (P & Q & N).
 destruct F as [(MEM & SP & SI & DI & BP & RD & WR) CDF].
 rewrite MEM,SP in ADDRESS;unfold bcopy_entry in ADDRESS;rewrite getmem_setmem in ADDRESS by (clear;lia).
 change (x=Addr 0x75d62) in ADDRESS;split;[exact ADDRESS|].
 unfold cdecl_returned,memory_move_reference in RETURN;simpl_stores in RETURN;rewrite MM,P in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 unfold bcopy_frame,unary_frame;rewrite MEMORY,ESP,ESI,EDI,EBP,READ,WRITE,SP,SI,DI,BP,RD,WR;psimpl.
 repeat split;first[assumption|reflexivity|rewrite EBX;exact BX].
Qed.
