(* Linked direct strcpy/stpcpy call and return transport. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_deep_stack i386_strings i386_binary_call
 i386_string_copy i386_byte_copy i386_copy_call i386_calls stpcpy_i386 stpcpy_proof strcpy_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strcpy_linked:=updateall2 strcpy_i386 stpcpy_i386.
Lemma strcpy_linked_caller:prog_subset strcpy_i386 strcpy_linked.
Proof.
 intros s a insn H. unfold strcpy_linked,updateall2,updateall,strcpy_i386,stpcpy_i386 in *.
 destruct a as [|a];[discriminate|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strcpy_linked_callee:prog_subset stpcpy_i386 strcpy_linked.
Proof. intros s a insn H. unfold strcpy_linked,updateall2,updateall. rewrite H;reflexivity. Qed.
Lemma strcpy_linked_welltyped:welltyped_prog x86typctx strcpy_linked.
Proof.
 intros s a. unfold strcpy_linked,updateall2,updateall.
 destruct (stpcpy_i386 s a) as [[sz q]|] eqn:M.
 - pose proof (stpcpy_i386.welltyped s a) as WT. rewrite M in WT;exact WT.
 - apply strcpy_i386.welltyped.
Qed.
Definition strcpy_post s0 s:=exists k,first_nul (s0 V_MEM32) (binary_arg2 s0) k /\
 cdecl_leaf_post (s0[V_MEM32:=strcpy_endmem s0 k]) (cdecl_arg s0) s.
Definition strcpy_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x76082=>Some (s=s0)
 |0x7608d=>Some (copy_call_frame s0 (strcpy_m2 s0) 28 s)
 |0x76092=>Some (exists k,copy_call_frame s0 (strcpy_endmem s0 k) 28 s /\first_nul (s0 V_MEM32) (binary_arg2 s0) k)
 |0x76099=>Some (strcpy_post s0 s)
 |_=>None end|_=>None end.
Definition strcpy_exit:=at_address 0x76099.
Lemma stpcpy_supported:forall s0,code_supported stpcpy_i386 (stpcpy_invs s0) stpcpy_exit.
Proof.
 intros s0 [|[[a|i] s] t] CODE;try (split;reflexivity).
 unfold stpcpy_i386,stpcpy_invs,stpcpy_exit,at_address in *.
 destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma strcpy_callee_disjoint:forall s0 a s t,stpcpy_i386 s a<>None ->
 strcpy_invs s0 ((Addr a,s)::t)=None /\strcpy_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t CODE. unfold stpcpy_i386,strcpy_invs,strcpy_exit,at_address in *.
 destruct a as [|a];[contradiction|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strcpy_callee_return:forall s0 sc k value x se,
 strcpy_pre s0 ->copy_call_frame s0 (strcpy_entry s0) 32 sc ->
 first_nul (sc V_MEM32) (binary_arg2 sc) k ->
 cdecl_returned (string_copy_reference sc k) value x se ->
 x=Addr (getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP)) ->
 x=Addr 0x76092 /\copy_call_frame s0 (strcpy_endmem s0 k) 28 se /\first_nul (s0 V_MEM32) (binary_arg2 s0) k.
Proof.
 intros s0 sc k value x se PRE F FIRST RETURN ADDRESS.
 pose proof (strcpy_callee_endmem s0 sc k PRE F (proj1 (proj2 FIRST))) as MM.
 pose proof (strcpy_callee_first s0 sc k PRE F FIRST) as ORIGINAL.
 destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
 rewrite MEM,SP in ADDRESS. unfold strcpy_entry in ADDRESS. rewrite getmem_setmem in ADDRESS by lia.
 change (x=Addr 0x76092) in ADDRESS. split;[exact ADDRESS|]. split;[|exact ORIGINAL].
 unfold cdecl_returned,string_copy_reference in RETURN. simpl_stores in RETURN.
 rewrite MM in RETURN. destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 unfold copy_call_frame. rewrite MEMORY,ESP,EBX,ESI,EDI,EBP,READ,WRITE,SP,BX,SI,DI,BP,RD,WR;psimpl.
 repeat split;reflexivity.
Qed.
Lemma strcpy_stpcpy_call:forall s0 sc,
 strcpy_pre s0 ->models x86typctx sc ->copy_call_frame s0 (strcpy_entry s0) 32 sc ->forall t,
 nextinv strcpy_linked (strcpy_invs s0) strcpy_exit true ((Addr 0x3f380,sc)::t).
Proof.
 intros s0 sc PRE MDL FRAME t.
 pose proof (strcpy_callee_pre s0 sc PRE MDL FRAME) as CPRE.
 unfold nextinv. intro XP0. eapply exec_subroutine with
 (Invs2:=closed_invs stpcpy_i386 (stpcpy_invs sc)) (xp2:=stpcpy_exit).
 - intros tl xs START. eapply satisfies_all_closed_pmono.
   + apply strcpy_linked_callee.
   + intros a s h EX NO. exact (proj1 (stpcpy_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ. apply stpcpy_correct_local;[exact CPRE|]. rewrite EQ;exact START.
 - apply may_call_closed.
   + apply strcpy_linked_callee.
   + apply stpcpy_supported.
   + apply strcpy_callee_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST. unfold get_postcondition in POST.
   destruct (stpcpy_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   unfold stpcpy_exit,at_address in EXIT. apply N.eqb_eq in EXIT;subst a.
   change (stpcpy_post sc sr) in POST. destruct POST as (k & FIRST & F & AX).
   assert (LOOK:strcpy_linked sr 0x3f3f1=Some (1,i386_ret)) by (apply strcpy_linked_callee;reflexivity).
   eapply NIStep';[reflexivity|exact LOOK|]. intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (string_copy_reference sc k) ((cdecl_arg sc+k) mod 2^32)
     (exitof (0x3f3f1+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strcpy_linked) (ret:=0x3f3f1) (s:=sr).
     - exact LOOK.
     - exact (conj AX F).
     - eapply CanStep;[exact LOOK|exact XS]. }
   assert (ADDRESS:exitof (0x3f3f1+1) x=Addr (getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP))).
   { pose proof (proj1 RETURN) as RA. unfold string_copy_reference in RA;simpl_stores in RA.
     rewrite string_copy_return_address in RA by (first[exact CPRE|exact (proj1 (proj2 FIRST))]). exact RA. }
   destruct (strcpy_callee_return s0 sc k _ _ _ PRE FRAME FIRST RETURN ADDRESS) as (PC & CF & RESULT).
   rewrite PC. apply NIHere'. change (exists j,copy_call_frame s0 (strcpy_endmem s0 j) 28 (reset_temps sr s2) /\first_nul (s0 V_MEM32) (binary_arg2 s0) j).
   exists k;exact (conj CF RESULT).
Qed.
