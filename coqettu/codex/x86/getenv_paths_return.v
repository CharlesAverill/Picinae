Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_strings i386_calls.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack getenv_initial getenv_i386 getenv_linked getenv_invariants.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma getenv_null_segment:forall s0 s t1,getenv_null s0 s ->
 nextinv getenv_linked (getenv_invs s0) getenv_exit false ((Addr 0x5020f,s)::t1).
Proof.
 intros s0 s t1 [(MF & SAVED & SP & RD & WR) RESULT].
 repeat x86_step;unfold getenv_restoring,environment_caller_frame;psimpl.
 split;[|exact RESULT]. split;[exact MF|]. split;[exact SAVED|]. repeat split;first[reflexivity|assumption].
Qed.
Lemma getenv_restore_segment:forall s0 s (PRE0:getenv_pre s0) t1,getenv_restoring s0 s ->
 nextinv getenv_linked (getenv_invs s0) getenv_exit false ((Addr 0x50211,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(MF & (BPLOAD & DILOAD & SILOAD & BXLOAD) & SP & RD & WR) RESULT].
 pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
 repeat x86_step;unfold getenv_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
 rewrite BXLOAD,SILOAD,DILOAD,BPLOAD.
 try rewrite (N.mod_small (s0 R_ESP) (2^32) SPB).
 split;[exact MF|]. split.
 - repeat split;first[reflexivity|assumption].
 - exact RESULT.
Qed.
