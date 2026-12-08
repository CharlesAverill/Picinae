(* Execute the verified comparator body and its actual RET to the caller cut. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_termios_speed.
From Picinae.coqettu.codex.x86 Require Import i386_array_search i386_array_callback i386_linear_search lsearch_memory lfind_memory lfind_world lfind_support lfind_program lfind_extend lfind_call_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lfind_actual_compare:forall s0 order (body:lfind_body s0 order) k seed sc,
 lfind_pre s0 ->linear_scan order (linear_count s0) k ->k<linear_count s0 ->lfind_world s0 seed ->
 models x86typctx sc ->lfind_call_frame s0 k seed 48 sc ->forall t,
 nextinv (lfind_linked s0 order body) (lfind_invs s0 order) lfind_exit true ((Addr (linear_comparator s0),sc)::t).
Proof.
 intros s0 order body k seed sc PRE SCAN LT WORLD MDL F t.
 pose proof (lfind_callee_pre s0 k seed sc PRE LT WORLD MDL F) as CPRE.
 unfold nextinv;intro XP0.
 eapply exec_subroutine with
  (Invs2:=closed_invs (lfind_callback_code s0 order body) (comparator_invs _ _ _ _ _ _ _ _ body k sc))
  (xp2:=comparator_exit _ _ _ _ _ _ _ _ body k sc).
 - intros tl xs START;eapply comparator_closed_correct;[apply lfind_linked_callback|exact CPRE|exact START].
 - apply lfind_callback_may_call.
 - intros a sr tl START XP UT POST.
   set (CEXIT:=comparator_exit _ _ _ _ _ _ _ _ body k sc) in *.
   set (CINV:=comparator_invs _ _ _ _ _ _ _ _ body k sc) in *.
   destruct (CEXIT ((Addr a,sr)::tl++t)) eqn:EXIT.
   2:{ unfold get_postcondition in POST;rewrite EXIT in POST;contradiction. }
   assert (OWN:lfind_callback_code s0 order body sr a<>None).
   { intro NO;pose proof (comparator_supported _ _ _ _ _ _ _ _ body k sc ((Addr a,sr)::tl++t) NO) as [INV BAD].
     change (CEXIT ((Addr a,sr)::tl++t)=false) in BAD;rewrite EXIT in BAD;discriminate. }
   destruct (lfind_callback_code s0 order body sr a) as [[sz q]|] eqn:CODE;[|contradiction].
   pose proof (lfind_linked_callback s0 order body sr a (sz,q) CODE) as LINK.
   assert (OWNPOST:true_inv (get_postcondition (lfind_callback_code s0 order body) CINV CEXIT a sr (tl++t))).
   { unfold get_postcondition in POST|-*;rewrite EXIT,LINK in POST;rewrite EXIT,CODE.
     rewrite (closed_invs_code _ CINV a sr (tl++t) (sz,q) CODE) in POST;exact POST. }
   pose proof (comparator_return _ _ _ _ _ _ _ _ body k sc a sr (tl++t) CPRE EXIT OWNPOST)
    as (m & value & RET & LEAF & CDF & RA & DATA & PROTECT & CMP).
   pose proof (lfind_linked_callback s0 order body sr a (1,i386_ret) RET) as LOOK.
   pose proof (lfind_callback_disjoint_cuts s0 order body a sr (tl++t) ltac:(rewrite CODE;discriminate)) as [CINVNONE CEXFALSE].
   eapply NIStep';[|exact LOOK|].
   { unfold effinv,effexit;rewrite CINVNONE,CEXFALSE,LOOK;reflexivity. }
   intros c2 s2 x XS.
   assert (STEP:can_step (lfind_linked s0 order body) ((exitof (a+1) x,reset_temps sr s2),(Addr a,sr))).
   { eapply CanStep;[exact LOOK|exact XS]. }
   pose proof (cdecl_ret_step _ a _ value sr _ _ LOOK LEAF STEP) as RETURN.
   assert (RDF:(reset_temps sr s2) R_DF=sc R_DF).
   { rewrite (termios_return_df _ a sr _ _ LOOK STEP);exact CDF. }
   destruct (lfind_callback_return s0 order k seed sc m value _ _ PRE SCAN LT WORLD F DATA PROTECT RA RETURN RDF CMP) as [TARGET COMPARED].
   rewrite TARGET;apply NIHere';change (lfind_compared s0 order (reset_temps sr s2));exact COMPARED.
Qed.
