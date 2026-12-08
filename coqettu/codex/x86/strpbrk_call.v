(* Closed actual strpbrk -> strcspn call and RET composition. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call i386_unary_call i386_span_stack i386_string_span strcspn_support strcspn_proof strcspn_i386 memset_i386 strchrnul_support strchrnul_i386 strlen_i386 pc_thunk_bx_i386 i386_zero_call.
From Picinae.coqettu.codex.x86 Require Import strpbrk_i386 i386_span_outer strpbrk_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strcspn_nested_supported:forall sc,code_supported strcspn_linked (strcspn_invs sc) strcspn_exit.
Proof.
 intros sc [|[[a|i] s] t] NO;try (split;reflexivity).
 unfold strcspn_linked,strchrnul_linked,updateall2,updateall,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in NO.
 unfold strcspn_invs,strcspn_exit,at_address;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma strpbrk_strcspn_disjoint:forall s0 a s t,strcspn_linked s a<>None ->
 strpbrk_invs s0 ((Addr a,s)::t)=None /\strpbrk_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold strcspn_linked,strchrnul_linked,updateall2,updateall,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in NO.
 unfold strpbrk_invs,strpbrk_exit,at_address;destruct a as [|a];[contradiction|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strpbrk_actual_call:forall s0 sc,strpbrk_pre s0 ->models x86typctx sc ->strpbrk_call_frame s0 (strpbrk_m5 s0) 32 sc ->sc R_EBX=strpbrk_got ->forall t,
 nextinv strpbrk_linked (strpbrk_invs s0) strpbrk_exit true ((Addr 0x3f440,sc)::t).
Proof.
 intros s0 sc PRE MDL F BX t;pose proof (strpbrk_callee_pre s0 sc PRE MDL F) as CPRE.
 unfold nextinv;intro XP0.
 eapply exec_subroutine with (Invs2:=closed_invs strcspn_linked (strcspn_invs sc)) (xp2:=strcspn_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply strpbrk_linked_callee.
   + intros a s h EX NO;exact (proj1 (strcspn_nested_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ;apply strcspn_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply strpbrk_linked_callee.
   + apply strcspn_nested_supported.
   + apply strpbrk_strcspn_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition,strcspn_exit,at_address in POST.
   destruct (a=?0x3f47a) eqn:EXIT;[|contradiction];apply N.eqb_eq in EXIT;subst a.
   change (strcspn_post sc sr) in POST;destruct POST as (k & MF & LEAF & DF & STOP).
   pose proof (strpbrk_original_stop s0 sc k PRE F STOP) as ORIGINAL.
   eapply NIStep';[reflexivity|reflexivity|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=sr V_MEM32]) k (exitof (0x3f47a+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strpbrk_linked) (ret:=0x3f47a) (s:=sr).
     - apply strpbrk_linked_callee;apply strcspn_linked_caller;reflexivity.
     - exact LEAF.
     - eapply CanStep;[reflexivity|exact XS]. }
   assert (RDF:(reset_temps sr s2) R_DF=0).
   { eapply zero_ret_step_df with (p:=strpbrk_linked) (ret:=0x3f47a) (s:=sr).
     - apply strpbrk_linked_callee;apply strcspn_linked_caller;reflexivity.
     - exact DF.
     - eapply CanStep;[reflexivity|exact XS]. }
   destruct (strpbrk_call_return s0 sc (sr V_MEM32) k _ _ PRE F BX MF RETURN RDF) as (PC & FRAME & AX).
   rewrite PC;apply NIHere';change (strpbrk_count s0 (reset_temps sr s2)).
   exists k;exact (conj FRAME (conj AX ORIGINAL)).
Qed.
