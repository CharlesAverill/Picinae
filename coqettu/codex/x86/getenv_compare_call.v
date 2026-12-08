(* Closed composition of each executed strncmp call in the environment loop. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_strings i386_bounded_stringcmp strncmp_i386 strncmp_support strncmp_proof.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack getenv_initial getenv_compare_setup getenv_compare_return getenv_linked getenv_invariants.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition getenv_comparison_frame s0 m n j sc:=
 getenv_exact_frame s0 (getenv_compare_entry s0 m n (environment_entry (s0 V_MEM32) (environment_vector s0) j)) 48 sc /\
 sc R_EDI=cdecl_arg s0 /\sc R_EBX=getenv_got /\sc R_EBP=n /\sc R_ESI=(environment_vector s0+4*j) mod 2^32.
Lemma getenv_compare_disjoint:forall s0 a s t,strncmp_i386 s a<>None ->
 getenv_invs s0 ((Addr a,s)::t)=None /\getenv_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t CODE;unfold strncmp_i386,getenv_invs,getenv_exit,at_address in *.
 destruct a as [|a];[contradiction|]. repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma getenv_comparison_return:forall s0 m n j sc stop value x se,
 getenv_pre s0 ->environment_memory_frame s0 m ->environment_saved4 s0 m ->getenv_loop_data s0 n j ->
 environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->getenv_comparison_frame s0 m n j sc ->
 bounded_byte_string_result (sc V_MEM32) (cdecl_arg sc) (strncmp_arg2 sc) (strncmp_count sc) value ->
 cdecl_returned (sc[V_MEM32:=strncmp_memory sc stop]) value x se ->
 x=Addr 0x5022d /\getenv_compare_after s0 se.
Proof.
 intros s0 m n j sc stop value x se PRE MF SAVED DATA NZ F RESULT RETURN.
 destruct DATA as (NAME & NV & TABLE & MISSES).
 destruct F as [F (DI & BX & BP & SI)].
 pose proof (getenv_compare_exit_memory s0 m n _ sc stop MF F) as MPOST.
 pose proof (getenv_compare_exit_saved s0 m n _ sc stop SAVED F) as SPOST.
 pose proof (getenv_compare_exit_ra s0 m n _ sc stop F) as RA.
 pose proof (getenv_compare_result_original s0 m n j sc value PRE MF NAME NV TABLE NZ F RESULT) as ORIGINAL.
 destruct F as (MEM & SP & RD & WR).
 unfold cdecl_returned in RETURN;simpl_stores in RETURN.
 destruct RETURN as (PC & AX & ESP & MM & RBX & RSI & RDI & RBP & READ & WRITE).
 rewrite RA in PC;change (x=Addr 0x5022d) in PC.
 split;[exact PC|]. unfold getenv_compare_after,environment_caller_frame.
 split.
 - rewrite MM,ESP,SP,READ,WRITE,RD,WR;psimpl.
   split;[exact MPOST|]. split;[exact SPOST|]. repeat split;reflexivity.
 - split;[rewrite RDI;exact DI|]. split;[rewrite RBX;exact BX|]. exists n,j.
   split;[exact (conj NAME (conj NV (conj TABLE MISSES)))|]. split;[exact NZ|].
   split;[rewrite RBP;exact BP|]. split;[rewrite RSI;exact SI|rewrite AX;exact ORIGINAL].
Qed.
Lemma getenv_strncmp_call:forall s0 m n j sc,getenv_pre s0 ->environment_memory_frame s0 m ->environment_saved4 s0 m ->
 getenv_loop_data s0 n j ->environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->
 models x86typctx sc ->getenv_comparison_frame s0 m n j sc ->forall t,
 nextinv getenv_linked (getenv_invs s0) getenv_exit true ((Addr 0x76285,sc)::t).
Proof.
 intros s0 m n j sc PRE MF SAVED DATA NZ MDL F t.
 destruct DATA as (NAME & NV & TABLE & MISSES).
 pose proof (getenv_compare_pre s0 m n j sc PRE MF NAME NV TABLE NZ MDL (proj1 F)) as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs strncmp_i386 (strncmp_invs sc)) (xp2:=strncmp_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply getenv_linked_strncmp.
   + intros a s ht EX NO;exact (proj1 (getenv_strncmp_supported sc ((Addr a,s)::ht) NO)).
   + intros xs' tl' EQ;apply strncmp_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply getenv_linked_strncmp.
   + apply getenv_strncmp_supported.
   + apply getenv_compare_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct (strncmp_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   unfold strncmp_exit,at_address in EXIT;apply N.eqb_eq in EXIT;subst a.
   change (strncmp_post sc sr) in POST;destruct POST as (stop & FRAME & OUTCOME).
   assert (LOOK:getenv_linked sr 0x762df=Some (1,i386_ret)) by (apply getenv_linked_strncmp;reflexivity).
   eapply NIStep';[reflexivity|exact LOOK|]. intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=strncmp_memory sc stop]) (sr R_EAX)
    (exitof (0x762df+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=getenv_linked) (ret:=0x762df) (s:=sr).
     - exact LOOK.
     - split;[reflexivity|exact FRAME].
     - eapply CanStep;[exact LOOK|exact XS]. }
   destruct (getenv_comparison_return s0 m n j sc stop _ _ _ PRE MF SAVED
    (conj NAME (conj NV (conj TABLE MISSES))) NZ F (strncmp_outcome_result sc stop _ OUTCOME) RETURN) as (PC & AFTER).
   rewrite PC;apply NIHere';exact AFTER.
Qed.
