(* Closed tail-transfer composition, sharing the actual memcpy RET as an exit. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_calls i386_memory_copy memcpy_i386 memcpy_support mempcpy_support.
From Picinae.coqettu.codex.x86 Require Import memmove_i386 i386_forward_copy memcpy_forward i386_memory_move memmove_support memmove_tail_transport.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Lemma memmove_memcpy_other_cuts:forall s0 a s tl,memcpy_i386 s a<>None ->a<>0x75de6 ->
 memmove_invs s0((Addr a,s)::tl)=None /\memmove_exit((Addr a,s)::tl)=false.
Proof.
 intros s0 a s tl CODE NE;unfold memcpy_i386,memmove_invs,memmove_exit,at_address in *.
 destruct a as[|a];[contradiction|];repeat(destruct a as[a|a|];cbn in *;try(split;reflexivity);try contradiction).
Qed.
Lemma memmove_tail_may_call:forall s0 sc,memmove_entry_frame s0 sc ->memory_copy_count s0<=msub 32(cdecl_arg s0)(binary_arg2 s0) ->
 may_call memmove_linked(memmove_invs s0)memmove_exit(closed_invs memcpy_i386(memcpy_invs sc))memcpy_exit.
Proof.
 intros s0 sc F SAFE;repeat split.
 - destruct t as[|[[a|i]s]tl].
   + destruct(mempcpy_memcpy_supported sc nil I)as[INV EXIT];unfold closed_invs,effinv,effexit,effinv_impl;rewrite INV,EXIT;destruct(memmove_invs s0 nil),(memmove_exit nil);simpl;tauto.
   + destruct(N.eq_dec a 0x75de6)as[EQ|NE].
     * subst a;unfold effinv,effexit,effinv_impl;change(memcpy_post sc s ->memmove_post s0 s);apply memmove_tail_post;assumption.
     * destruct(memcpy_i386 s a)as[insn|]eqn:IL.
       -- destruct(memmove_memcpy_other_cuts s0 a s tl ltac:(rewrite IL;discriminate)NE)as[CINV CEXIT].
          pose proof(memmove_linked_memcpy s a insn IL)as LOOK.
          unfold effinv,effexit,effinv_impl;rewrite CINV,CEXIT,LOOK;destruct(closed_invs memcpy_i386(memcpy_invs sc)((Addr a,s)::tl)),(memcpy_exit((Addr a,s)::tl));simpl;tauto.
       -- destruct(mempcpy_memcpy_supported sc((Addr a,s)::tl)IL)as[INV EXIT].
          unfold closed_invs,effinv,effexit,effinv_impl;rewrite INV,EXIT,IL;destruct(memmove_invs s0((Addr a,s)::tl)),(memmove_exit((Addr a,s)::tl)),(memmove_linked s a);simpl;tauto.
   + destruct(mempcpy_memcpy_supported sc((Raise i,s)::tl)I)as[INV EXIT].
     unfold closed_invs,effinv,effexit,effinv_impl;rewrite INV,EXIT;destruct(memmove_invs s0((Raise i,s)::tl)),(memmove_exit((Raise i,s)::tl));simpl;tauto.
 - destruct t as[|[[a|i]s]tl].
   + exact(proj2(mempcpy_memcpy_supported sc nil I)).
   + destruct(memmove_linked s a)as[insn|]eqn:LOOK;[reflexivity|].
     assert(NO:memcpy_i386 s a=None).
     { destruct(memcpy_i386 s a)as[q|]eqn:IL;[pose proof(memmove_linked_memcpy s a q IL);congruence|reflexivity]. }
     exact(proj2(mempcpy_memcpy_supported sc((Addr a,s)::tl)NO)).
   + destruct(mempcpy_memcpy_supported sc((Raise i,s)::tl)I)as[INV EXIT];unfold closed_invs;rewrite INV;exact EXIT.
Qed.
Lemma memmove_actual_tail:forall s0 sc,memory_move_pre s0 ->memmove_entry_frame s0 sc ->models x86typctx sc ->
 memory_copy_count s0<=msub 32(cdecl_arg s0)(binary_arg2 s0) ->forall t,
 nextinv memmove_linked(memmove_invs s0)memmove_exit true((Addr 0x75dad,sc)::t).
Proof.
 intros s0 sc PRE F MDL SAFE t;pose proof(memmove_tail_pre s0 sc PRE F MDL SAFE)as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with(Invs2:=closed_invs memcpy_i386(memcpy_invs sc))(xp2:=memcpy_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply memmove_linked_memcpy.
   + intros a s h EX NO;exact(proj1(mempcpy_memcpy_supported sc((Addr a,s)::h)NO)).
   + intros xs' tl' EQ;apply memcpy_forward_correct_local;[exact CPRE|exact(eq_trans EQ START)].
 - apply memmove_tail_may_call;assumption.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct(memcpy_exit((Addr a,sr)::tl++t))eqn:EXIT;[|contradiction].
   unfold memcpy_exit,at_address in EXIT;apply N.eqb_eq in EXIT;subst a.
   assert(LOOK:memmove_linked sr 0x75de6=Some(1,i386_ret))by(apply memmove_linked_memcpy;reflexivity).
   rewrite LOOK in POST;rewrite(closed_invs_code memcpy_i386(memcpy_invs sc)0x75de6 sr(tl++t)(1,i386_ret)eq_refl)in POST.
   apply NIHere';change(memmove_post s0 sr);apply(memmove_tail_post s0 sc sr F SAFE);exact POST.
Qed.
