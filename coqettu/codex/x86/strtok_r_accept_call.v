(* Closed actual strtok_r -> strspn call, execution-derived stop and return. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_zero_call i386_binary_call i386_span_stack i386_string_span strspn_support strspn_proof i386_accept_span i386_accept_stack strspn_i386 memset_i386 strchrnul_support strchrnul_i386 strlen_i386 pc_thunk_bx_i386.

From Picinae.coqettu.codex.x86 Require Import i386_token_span.
From Picinae.coqettu.codex.x86 Require Import strtok_r_i386 strtok_r_memory strtok_r_second_memory strtok_r_result strtok_r_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strspn_nested_supported:forall sc,code_supported strspn_i386 (strspn_invs sc) strspn_exit.
Proof.
 intros sc [|[[a|i] s] t] NO;try (split;reflexivity).
 unfold strspn_i386 in NO;unfold strspn_invs,strspn_exit,at_address;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma strtok_r_strspn_disjoint:forall s0 a s t,strspn_i386 s a<>None ->
 strtok_r_invs s0 ((Addr a,s)::t)=None /\strtok_r_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold strspn_i386 in NO.
 unfold strtok_r_invs,strtok_r_exit,at_address;destruct a as [|a];[contradiction|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strtok_r_actual_accept_call:forall s0 sc,strtok_r_pre s0 ->strtok_r_input s0<>0 ->models x86typctx sc ->strtok_r_seed_frame s0 (strtok_r_m6 s0) 32 sc ->forall t,
 nextinv strtok_r_linked (strtok_r_invs s0) strtok_r_exit true ((Addr 0x3f5c0,sc)::t).
Proof.
 intros s0 sc PRE NZ MDL F t;pose proof (strtok_r_accept_callee_pre s0 sc PRE NZ MDL F) as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs strspn_i386 (strspn_invs sc)) (xp2:=strspn_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply strtok_r_linked_accept.
   + intros a s h EX NO;exact (proj1 (strspn_nested_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ;apply strspn_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply strtok_r_linked_accept.
   + apply strspn_nested_supported.
   + apply strtok_r_strspn_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition,strspn_exit,at_address in POST.
   destruct (a=?0x3f630) eqn:EXIT;[|contradiction];apply N.eqb_eq in EXIT;subst a.
   change (strspn_post sc sr) in POST;destruct POST as (k & MF & LEAF & DF & STOP).
   pose proof (strtok_r_original_skip s0 sc k PRE NZ F STOP) as ORIGINAL.
   eapply NIStep';[reflexivity|reflexivity|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=sr V_MEM32]) k (exitof (0x3f630+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strtok_r_linked) (ret:=0x3f630) (s:=sr).
     - apply strtok_r_linked_accept;reflexivity.
     - exact LEAF.
     - eapply CanStep;[reflexivity|exact XS]. }
   rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 F)))))))) in DF.
   assert (RDF:(reset_temps sr s2) R_DF=0).
   { eapply zero_ret_step_df with (p:=strtok_r_linked) (ret:=0x3f630) (s:=sr).
     - apply strtok_r_linked_accept;reflexivity.
     - exact DF.
     - eapply CanStep;[reflexivity|exact XS]. }
   destruct (strtok_r_accept_call_return s0 sc (sr V_MEM32) k _ _ PRE F MF RETURN RDF) as (PC & FRAME & AX).
   rewrite PC;apply NIHere';change (strtok_r_skip_count s0 (reset_temps sr s2));split;[exact NZ|];exists k;exact (conj FRAME (conj AX ORIGINAL)).
Qed.
