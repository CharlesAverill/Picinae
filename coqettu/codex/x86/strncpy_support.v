Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_copy_call i386_calls i386_zero_call
 pc_thunk_ax_i386 memset_i386.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy stpncpy_i386 stpncpy_support stpncpy_proof i386_bounded_copy_wrapper strncpy_i386.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition strncpy_linked:=updateall2 strncpy_i386 stpncpy_linked.
Lemma strncpy_linked_caller:prog_subset strncpy_i386 strncpy_linked.
Proof.
 intros s a insn H. unfold strncpy_linked,stpncpy_linked,updateall2,updateall,
 strncpy_i386,stpncpy_i386,pc_thunk_ax_i386,memset_i386 in *.
 destruct a as [|a];[discriminate|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strncpy_linked_callee:prog_subset stpncpy_linked strncpy_linked.
Proof. intros s a insn H. unfold strncpy_linked,updateall2,updateall. rewrite H;reflexivity. Qed.
Lemma strncpy_linked_welltyped:welltyped_prog x86typctx strncpy_linked.
Proof.
 intros s a. unfold strncpy_linked,updateall2,updateall.
 destruct (stpncpy_linked s a) as [[sz q]|] eqn:M.
 - pose proof (stpncpy_linked_welltyped s a) as WT. rewrite M in WT;exact WT.
 - apply strncpy_i386.welltyped.
Qed.
Definition strncpy_after s0 s:=exists h k di,copy_call_frame s0 (s V_MEM32) 28 s /\
 bounded_copy_stop s0 k /\bounded_copy_history k h /\strncpy_result s0 h k di (s V_MEM32) /\s R_DF=0.
Definition strncpy_post s0 s:=exists h k di,bounded_copy_stop s0 k /\bounded_copy_history k h /\
 strncpy_result s0 h k di (s V_MEM32) /\cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) (cdecl_arg s0) s /\s R_DF=0.
Definition strncpy_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x762e4=>Some (s=s0)
 |0x762f3=>Some (copy_call_frame s0 (strncpy_m3 s0) 28 s /\s R_DF=0)
 |0x762f8=>Some (strncpy_after s0 s)
 |0x762ff=>Some (strncpy_post s0 s)
 |_=>None end|_=>None end.
Definition strncpy_exit:=at_address 0x762ff.
Lemma stpncpy_supported:forall s0,code_supported stpncpy_linked (stpncpy_invs s0) stpncpy_exit.
Proof.
 intros s0 [|[[a|i] s] t] CODE;try (split;reflexivity).
 unfold stpncpy_linked,updateall2,updateall,stpncpy_i386,pc_thunk_ax_i386,memset_i386,
 stpncpy_invs,stpncpy_exit,at_address in *.
 destruct a as [|a];[split;reflexivity|]. repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma strncpy_callee_disjoint:forall s0 a s t,stpncpy_linked s a<>None ->
 strncpy_invs s0 ((Addr a,s)::t)=None /\strncpy_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t CODE. unfold stpncpy_linked,updateall2,updateall,stpncpy_i386,pc_thunk_ax_i386,memset_i386,
 strncpy_invs,strncpy_exit,at_address in *.
 destruct a as [|a];[contradiction|]. repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strncpy_callee_return:forall s0 sc h k di m value x se,
 strncpy_pre s0 ->bounded_copy_pre sc ->copy_call_frame s0 (strncpy_entry s0) 32 sc ->
 bounded_copy_stop sc k ->bounded_copy_result sc h k di m ->cdecl_returned (sc[V_MEM32:=m]) value x se ->
 x=Addr 0x762f8 /\copy_call_frame s0 m 28 se /\bounded_copy_stop s0 k /\strncpy_result s0 h k di m.
Proof.
 intros s0 sc h k di m value x se PRE CPRE F STOP RESULT RETURN.
 pose proof (strncpy_stop_transport s0 sc k PRE F STOP) as OST.
 pose proof (strncpy_result_transport s0 sc h k di m PRE F STOP RESULT) as ORE.
 pose proof (bounded_copy_result_stack sc h k di m 0 CPRE ltac:(lia) RESULT) as RA.
 rewrite msub_0_r,!getmem_mod_l in RA.
 pose proof (bounded_copy_pad_outer sc h k di 0 ltac:(lia)) as ORIGINAL;rewrite N.add_0_l in ORIGINAL.
 rewrite ORIGINAL in RA. destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
 unfold cdecl_returned in RETURN;simpl_stores in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 rewrite RA,MEM,SP in PC. unfold strncpy_entry in PC;rewrite getmem_setmem in PC by lia.
 change (x=Addr 0x762f8) in PC. split;[exact PC|]. split.
 - unfold copy_call_frame;rewrite MEMORY,ESP,EBX,ESI,EDI,EBP,READ,WRITE,SP,BX,SI,DI,BP,RD,WR;psimpl.
   repeat split;reflexivity.
 - exact (conj OST ORE).
Qed.
Lemma strncpy_stpncpy_call:forall s0 sc,
 strncpy_pre s0 ->models x86typctx sc ->copy_call_frame s0 (strncpy_entry s0) 32 sc ->sc R_DF=0 ->forall t,
 nextinv strncpy_linked (strncpy_invs s0) strncpy_exit true ((Addr 0x31300,sc)::t).
Proof.
 intros s0 sc PRE MDL FRAME DF t.
 pose proof (strncpy_nested_pre s0 sc PRE MDL FRAME DF) as CPRE.
 unfold nextinv;intro XP0. eapply exec_subroutine with
 (Invs2:=closed_invs stpncpy_linked (stpncpy_invs sc)) (xp2:=stpncpy_exit).
 - intros tl xs START. eapply satisfies_all_closed_pmono.
   + apply strncpy_linked_callee.
   + intros a s ht EX NO. exact (proj1 (stpncpy_supported sc ((Addr a,s)::ht) NO)).
   + intros xs' tl' EQ. apply stpncpy_correct_local;[exact CPRE|]. rewrite EQ;exact START.
 - apply may_call_closed.
   + apply strncpy_linked_callee.
   + apply stpncpy_supported.
   + apply strncpy_callee_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST. unfold get_postcondition in POST.
   destruct (stpncpy_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   unfold stpncpy_exit,at_address in EXIT. apply N.eqb_eq in EXIT;subst a.
   change (stpncpy_post sc sr) in POST. destruct POST as (h & k & di & STOP & HIST & RESULT & POST & RDF).
   assert (LOOK:strncpy_linked sr 0x313ef=Some (1,i386_ret)) by
    (apply strncpy_linked_callee;apply stpncpy_linked_caller;reflexivity).
   eapply NIStep';[reflexivity|exact LOOK|]. intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=sr V_MEM32]) ((cdecl_arg sc+k) mod 2^32)
     (exitof (0x313ef+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strncpy_linked) (ret:=0x313ef) (s:=sr).
     - exact LOOK.
     - exact POST.
     - eapply CanStep;[exact LOOK|exact XS]. }
   pose proof (zero_ret_df sr c2 s2 x XS RDF) as DF2.
   destruct (strncpy_callee_return s0 sc h k di (sr V_MEM32) _ _ _ PRE CPRE FRAME STOP RESULT RETURN)
     as (PC & F & OST & ORE).
   rewrite PC. apply NIHere'. change (strncpy_after s0 (reset_temps sr s2)).
   unfold strncpy_after. exists h,k,di.
   pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MEMORY;simpl_stores in MEMORY.
   rewrite MEMORY;exact (conj F (conj OST (conj HIST (conj ORE DF2)))).
Qed.
