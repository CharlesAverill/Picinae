(* Closed actual cfsetspeed -> cfsetospeed call, both success/error returns. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call i386_unary_call pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed cfsetspeed_memory cfsetspeed_i386 cfsetspeed_support cfsetispeed_i386 cfsetospeed_i386 __errno_location_i386 cfsetospeed_support cfsetospeed_proof.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma cfsetospeed_nested_supported:forall sc,code_supported cfsetospeed_linked (cfsetospeed_invs sc) cfsetospeed_exit.
Proof.
 intros sc [|[[a|i] s] t] NO;try (split;reflexivity).
 unfold cfsetospeed_linked,updateall2,updateall,cfsetospeed_i386,__errno_location_i386 in NO.
 unfold cfsetospeed_invs,cfsetospeed_exit,at_address;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma cfsetspeed_output_disjoint:forall s0 a s t,cfsetospeed_linked s a<>None ->
 cfsetspeed_invs s0 ((Addr a,s)::t)=None /\cfsetspeed_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold cfsetospeed_linked,updateall2,updateall,cfsetospeed_i386,__errno_location_i386 in NO.
 unfold cfsetspeed_invs,cfsetspeed_exit,at_address;destruct a as [|a];[contradiction|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma cfsetspeed_output_call:forall s0 sc,cfsetspeed_pre s0 ->models x86typctx sc ->unary_frame s0 (cfsetspeed_m5 s0) 48 sc ->
 sc R_EBX=cfsetspeed_got ->sc R_GS_BASE=s0 R_GS_BASE ->sc R_DF=s0 R_DF ->forall t,
 nextinv cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit true ((Addr 0x76c96,sc)::t).
Proof.
 intros s0 sc PRE MDL F BX GS DF t;pose proof (cfsetspeed_first_pre s0 sc PRE MDL F GS) as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs cfsetospeed_linked (cfsetospeed_invs sc)) (xp2:=cfsetospeed_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply cfsetspeed_linked_output.
   + intros a s h EX NO;exact (proj1 (cfsetospeed_nested_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ;apply cfsetospeed_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply cfsetspeed_linked_output.
   + apply cfsetospeed_nested_supported.
   + apply cfsetspeed_output_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition,cfsetospeed_exit,at_address in POST.
   destruct (a=?0x76cbb) eqn:EXIT;[|contradiction];apply N.eqb_eq in EXIT;subst a.
   change (termios_post false sc 0x76cc1 sr) in POST;destruct POST as [LEAF RDF].
   eapply NIStep';[reflexivity|reflexivity|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=termios_endmem false sc 0x76cc1]) (termios_result sc) (exitof (0x76cbb+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=cfsetspeed_linked) (ret:=0x76cbb) (s:=sr).
     - apply cfsetspeed_linked_output;apply cfsetospeed_linked_caller;reflexivity.
     - exact LEAF.
     - eapply CanStep;[reflexivity|exact XS]. }
   assert (DF2:(reset_temps sr s2) R_DF=sc R_DF).
   { rewrite <-RDF;eapply termios_return_df with (prog:=cfsetspeed_linked) (ret:=0x76cbb) (s:=sr).
     - apply cfsetspeed_linked_output;apply cfsetospeed_linked_caller;reflexivity.
     - eapply CanStep;[reflexivity|exact XS]. }
   destruct (cfsetspeed_output_return s0 sc _ _ PRE MDL F BX GS RETURN DF2 DF) as [PC FRAME].
   rewrite PC;apply NIHere';exact FRAME.
Qed.
