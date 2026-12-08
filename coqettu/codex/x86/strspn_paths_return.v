(* Executed pointer subtraction, original first-stop bound and saved-register RET. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import strspn_i386 i386_accept_span i386_accept_stack strspn_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strspn_count_segment:forall s0 s,strspn_stop s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f627,s)::t).
Proof.
 intros s0 s (k & (MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) & AX & STOP) t.
 pose proof (accept_span_above_read s0 (s V_MEM32) 4 MF ltac:(clear;lia)) as ARG.
 pose proof (accept_span_stop_bound _ _ _ _ STOP) as KB;repeat x86_step.
 unfold strspn_restore,strspn_frame;psimpl;rewrite ARG;fold (cdecl_arg s0);psimpl;try rewrite (N.mod_small k (2^32) KB).
 exists k;split;[repeat split;first[assumption|reflexivity]|];exact (conj eq_refl STOP).
Qed.
Lemma strspn_restore_segment:forall s0 s,accept_span_pre s0 ->strspn_restore s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f62b,s)::t).
Proof.
 intros s0 s PRE (k & (MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) & AX & STOP) t.
 pose proof (proj1 PRE R_ESP 32 eq_refl) as SPB;repeat x86_step.
 unfold strspn_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl;rewrite SSI,SBX,(N.mod_small _ _ SPB).
 exists k;split;[exact MF|];split;[repeat split;first[assumption|reflexivity]|];exact (conj DF STOP).
Qed.
