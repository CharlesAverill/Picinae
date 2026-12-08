(* Closed actual strtok_r -> strcspn call, execution-derived stop and return. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_accept_span i386_span_outer i386_common i386_calls i386_zero_call i386_binary_call i386_span_stack i386_string_span strcspn_support strcspn_proof strpbrk_call strcspn_i386 memset_i386 strchrnul_support strchrnul_i386 strlen_i386 pc_thunk_bx_i386.

From Picinae.coqettu.codex.x86 Require Import i386_token_span.
From Picinae.coqettu.codex.x86 Require Import strtok_r_i386 strtok_r_memory strtok_r_second_memory strtok_r_result strtok_r_support strtok_r_second_return.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strtok_r_strcspn_disjoint:forall s0 a s t,strcspn_linked s a<>None ->
 strtok_r_invs s0 ((Addr a,s)::t)=None /\strtok_r_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold strcspn_linked,strchrnul_linked,updateall2,updateall,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in NO.
 unfold strtok_r_invs,strtok_r_exit,at_address;destruct a as [|a];[contradiction|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strtok_r_actual_reject_call:forall s0 skip seed sc,strtok_r_pre s0 ->strtok_r_input s0<>0 ->accept_span_stop (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip ->
 getmem 32 LittleE 1 (s0 V_MEM32) (strtok_r_input s0+skip)<>0 ->span_outer_memory_frame s0 seed ->strtok_r_saved s0 seed ->
 models x86typctx sc ->strtok_r_second_frame s0 skip seed 32 sc ->forall t,
 nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit true ((Addr 0x3f440,sc)::t).
Proof.
 intros s0 skip seed sc PRE NZ SKIP BYTE SEED SS MDL F t;pose proof (strtok_r_second_pre s0 skip seed sc PRE NZ SKIP SEED MDL F) as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs strcspn_linked (strcspn_invs sc)) (xp2:=strcspn_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply strtok_r_linked_reject.
   + intros a s h EX NO;exact (proj1 (strcspn_nested_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ;apply strcspn_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply strtok_r_linked_reject.
   + apply strcspn_nested_supported.
   + apply strtok_r_strcspn_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition,strcspn_exit,at_address in POST.
   destruct (a=?0x3f47a) eqn:EXIT;[|contradiction];apply N.eqb_eq in EXIT;subst a.
   change (strcspn_post sc sr) in POST;destruct POST as (k & MF & LEAF & DF & STOP).
   pose proof (strtok_r_original_token s0 skip seed sc k PRE NZ SKIP BYTE SEED F STOP) as ORIGINAL.
   eapply NIStep';[reflexivity|reflexivity|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=sr V_MEM32]) k (exitof (0x3f47a+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strtok_r_linked) (ret:=0x3f47a) (s:=sr).
     - apply strtok_r_linked_reject;apply strcspn_linked_caller;reflexivity.
     - exact LEAF.
     - eapply CanStep;[reflexivity|exact XS]. }
   assert (RDF:(reset_temps sr s2) R_DF=0).
   { eapply zero_ret_step_df with (p:=strtok_r_linked) (ret:=0x3f47a) (s:=sr).
     - apply strtok_r_linked_reject;apply strcspn_linked_caller;reflexivity.
     - exact DF.
     - eapply CanStep;[reflexivity|exact XS]. }
   destruct (strtok_r_second_call_return s0 skip seed sc (sr V_MEM32) k _ _ SEED SS F MF RETURN RDF) as (PC & FRAME & AX).
   rewrite PC;apply NIHere';change (strtok_r_token_count s0 (reset_temps sr s2));split;[exact NZ|];exists skip,k;exact (conj FRAME (conj AX ORIGINAL)).
Qed.
