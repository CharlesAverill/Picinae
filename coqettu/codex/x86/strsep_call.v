(* Closed actual strsep -> strcspn call, execution-derived stop and return. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_zero_call i386_binary_call i386_span_stack i386_string_span strcspn_support strcspn_proof strpbrk_call strcspn_i386 memset_i386 strchrnul_support strchrnul_i386 strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import strsep_i386 strsep_memory strsep_result strsep_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strsep_strcspn_disjoint:forall s0 a s t,strcspn_linked s a<>None ->
 strsep_invs s0 ((Addr a,s)::t)=None /\strsep_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold strcspn_linked,strchrnul_linked,updateall2,updateall,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in NO.
 unfold strsep_invs,strsep_exit,at_address;destruct a as [|a];[contradiction|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strsep_actual_call:forall s0 sc,strsep_pre s0 ->strsep_input s0<>0 ->models x86typctx sc ->strsep_seed_frame s0 (strsep_m6 s0) 32 sc ->forall t,
 nextinv strsep_linked (strsep_invs s0) strsep_exit true ((Addr 0x3f440,sc)::t).
Proof.
 intros s0 sc PRE NZ MDL F t;pose proof (strsep_callee_pre s0 sc PRE NZ MDL F) as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs strcspn_linked (strcspn_invs sc)) (xp2:=strcspn_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply strsep_linked_callee.
   + intros a s h EX NO;exact (proj1 (strcspn_nested_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ;apply strcspn_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply strsep_linked_callee.
   + apply strcspn_nested_supported.
   + apply strsep_strcspn_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition,strcspn_exit,at_address in POST.
   destruct (a=?0x3f47a) eqn:EXIT;[|contradiction];apply N.eqb_eq in EXIT;subst a.
   change (strcspn_post sc sr) in POST;destruct POST as (k & MF & LEAF & DF & STOP).
   pose proof (strsep_original_stop s0 sc k PRE NZ F STOP) as ORIGINAL.
   eapply NIStep';[reflexivity|reflexivity|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=sr V_MEM32]) k (exitof (0x3f47a+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strsep_linked) (ret:=0x3f47a) (s:=sr).
     - apply strsep_linked_callee;apply strcspn_linked_caller;reflexivity.
     - exact LEAF.
     - eapply CanStep;[reflexivity|exact XS]. }
   assert (RDF:(reset_temps sr s2) R_DF=0).
   { eapply zero_ret_step_df with (p:=strsep_linked) (ret:=0x3f47a) (s:=sr).
     - apply strsep_linked_callee;apply strcspn_linked_caller;reflexivity.
     - exact DF.
     - eapply CanStep;[reflexivity|exact XS]. }
   destruct (strsep_call_return s0 sc (sr V_MEM32) k _ _ PRE F MF RETURN RDF) as (PC & FRAME & AX).
   rewrite PC;apply NIHere';change (strsep_count s0 (reset_temps sr s2));split;[exact NZ|];exists k;exact (conj FRAME (conj AX ORIGINAL)).
Qed.
