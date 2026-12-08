(* Linked actual PIC and memcpy calls, exact wrapper cut states. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_unary_call i386_calls i386_binary_call i386_memory_copy memcpy_i386 memcpy_support memcpy_proof pc_thunk_bx_i386 i386_zero_call.
From Picinae.coqettu.codex.x86 Require Import i386_memory_copy_call mempcpy_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition mempcpy_linked:=updateall2 mempcpy_i386 (updateall2 pc_thunk_bx_i386 memcpy_i386).
Lemma mempcpy_linked_caller:prog_subset mempcpy_i386 mempcpy_linked.
Proof.
 intros s a insn H;unfold mempcpy_linked,updateall2,updateall,mempcpy_i386,pc_thunk_bx_i386,memcpy_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma mempcpy_linked_memcpy:prog_subset memcpy_i386 mempcpy_linked.
Proof. intros s a insn H;unfold mempcpy_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma mempcpy_linked_thunk:prog_subset pc_thunk_bx_i386 mempcpy_linked.
Proof.
 intros s a insn H;unfold mempcpy_linked,updateall2,updateall,pc_thunk_bx_i386,memcpy_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma mempcpy_linked_welltyped:welltyped_prog x86typctx mempcpy_linked.
Proof.
 intros s a;unfold mempcpy_linked,updateall2,updateall.
 destruct (memcpy_i386 s a) as [[sz q]|] eqn:M.
 - pose proof (memcpy_i386.welltyped s a) as WT;rewrite M in WT;exact WT.
 - destruct (pc_thunk_bx_i386 s a) as [[sz q]|] eqn:T.
   + pose proof (pc_thunk_bx_i386.welltyped s a) as WT;rewrite T in WT;exact WT.
   + apply mempcpy_i386.welltyped.
Qed.
Definition mempcpy_post s0 s:=cdecl_leaf_post (mempcpy_reference s0) ((cdecl_arg s0+memory_copy_count s0) mod 2^32) s /\s R_DF=0.
Definition mempcpy_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x75ef6=>Some (s=s0)
 |0x75ef7=>Some (mempcpy_frame s0 (unary_m1 s0) 4 s)
 |0x75efc=>Some (mempcpy_frame s0 (mempcpy_m2 s0) 4 s /\s R_EBX=0x75efc)
 |0x75f11=>Some (mempcpy_frame s0 (mempcpy_m5 s0) 28 s /\s R_EBX=0xb4f9c)
 |0x75f16=>Some (mempcpy_frame s0 (mempcpy_endmem s0) 28 s /\s R_EBX=0xb4f9c /\s R_EAX=cdecl_arg s0)
 |0x75f1e=>Some (mempcpy_post s0 s)
 |_=>None end|_=>None end.
Definition mempcpy_exit:=at_address 0x75f1e.
Theorem mempcpy_preserves_df:forall_endstates mempcpy_linked (fun _ s _ s'=>s R_DF=s' R_DF).
Proof. apply noassign_prog_same;prove_noassign. Qed.
Lemma mempcpy_memcpy_supported:forall sc,code_supported memcpy_i386 (memcpy_invs sc) memcpy_exit.
Proof.
 intros sc [|[[a|i] s] t] NO;try (split;reflexivity).
 unfold memcpy_i386,memcpy_invs,memcpy_exit,at_address in *;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma mempcpy_memcpy_disjoint:forall s0 a s t,memcpy_i386 s a<>None ->
 mempcpy_invs s0 ((Addr a,s)::t)=None /\mempcpy_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold memcpy_i386,mempcpy_invs,mempcpy_exit,at_address in *.
 destruct a as [|a];[contradiction|];repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma mempcpy_callee_return:forall s0 sc x se,mempcpy_pre s0 ->mempcpy_frame s0 (mempcpy_entry s0) 32 sc ->sc R_EBX=0xb4f9c ->
 cdecl_returned (memory_copy_reference sc) (cdecl_arg sc) x se ->se R_DF=0 ->
 x=Addr (getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP)) ->
 x=Addr 0x75f16 /\mempcpy_frame s0 (mempcpy_endmem s0) 28 se /\se R_EBX=0xb4f9c /\se R_EAX=cdecl_arg s0.
Proof.
 intros s0 sc x se PRE F BX RETURN DF ADDRESS.
 pose proof (mempcpy_callee_endmem s0 sc PRE F) as MM.
 pose proof (mempcpy_callee_args s0 sc F) as (P & Q & N).
 destruct F as [(MEM & SP & SI & DI & BP & RD & WR) CDF].
 rewrite MEM,SP in ADDRESS;unfold mempcpy_entry in ADDRESS;rewrite getmem_setmem in ADDRESS by (clear;lia).
 change (x=Addr 0x75f16) in ADDRESS;split;[exact ADDRESS|].
 unfold cdecl_returned,memory_copy_reference in RETURN;simpl_stores in RETURN;rewrite MM,P in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 unfold mempcpy_frame,unary_frame;rewrite MEMORY,ESP,ESI,EDI,EBP,READ,WRITE,SP,SI,DI,BP,RD,WR;psimpl.
 repeat split;first[assumption|reflexivity|rewrite EBX;exact BX].
Qed.
