(* Execute the real conditional tail jump; no CALL or extra return address. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_memory_copy.
From Picinae.coqettu.codex.x86 Require Import memmove_i386 i386_memory_move memmove_support memmove_tail.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Lemma memmove_branch_segment:forall s0 s,memory_move_pre s0 ->models x86typctx s ->memmove_branch s0 s ->forall t,
 nextinv memmove_linked(memmove_invs s0)memmove_exit false((Addr 0x75df3,s)::t).
Proof.
 intros s0 s PRE MDL[F CF]t.
 assert(LOOK:=memmove_linked_caller s 0x75df3 _ eq_refl).
 destruct(msub 32(cdecl_arg s0)(binary_arg2 s0)<?memory_copy_count s0)eqn:DIR;cbn in CF.
 - eapply NIStep;[|exact LOOK|].
   + unfold effinv,effexit;rewrite LOOK;reflexivity.
   + ISA_symbolic_interp;eapply nextinv_here;[reflexivity|];unfold memmove_back;split.
     * unfold memmove_entry_frame in F|-*;destruct F as(MEM & SP & BX & SI & DI & BP & RD & WR & DF);psimpl;repeat split;first[reflexivity|assumption].
     * apply N.ltb_lt;exact DIR.
 - eapply NIStep;[|exact LOOK|].
   + unfold effinv,effexit;rewrite LOOK;reflexivity.
   + ISA_symbolic_interp;eapply models_after_steps with(t1:=nil);[exact MDL|apply memmove_linked_welltyped|];intro CMDL.
     apply memmove_actual_tail with(s0:=s0).
     * exact PRE.
     * unfold memmove_entry_frame in F|-*;destruct F as(MEM & SP & BX & SI & DI & BP & RD & WR & DF);psimpl;repeat split;first[reflexivity|assumption].
     * exact CMDL.
     * apply N.ltb_ge;exact DIR.
Qed.
