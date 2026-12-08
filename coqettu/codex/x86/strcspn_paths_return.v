Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386 strcspn_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strcspn_count_segment:forall s0 s t1,strcspn_stop s0 44 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f4de,s)::t1).
Proof.
 intros s0 s t1 (k & (MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) & AX & STOP).
 pose proof (span_above_read s0 (s V_MEM32) 4 MF ltac:(clear;lia)) as INPUT.
 pose proof (string_span_stop_bound _ _ _ _ STOP) as KB.
 repeat x86_step;unfold strcspn_prepop,span_frame;psimpl;rewrite INPUT;fold (cdecl_arg s0);psimpl.
 try rewrite (N.mod_small k (2^32) KB);exists k;split;[repeat split;first[assumption|reflexivity]|]. split;[reflexivity|exact STOP].
Qed.
Lemma strcspn_short_count_segment:forall s0 s t1,strcspn_stop s0 60 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f46e,s)::t1).
Proof.
 intros s0 s t1 (k & (MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) & AX & STOP).
 pose proof (span_above_read s0 (s V_MEM32) 4 MF ltac:(clear;lia)) as INPUT.
 pose proof (string_span_stop_bound _ _ _ _ STOP) as KB.
 repeat x86_step;unfold strcspn_prepop,span_frame;psimpl;rewrite INPUT;fold (cdecl_arg s0);psimpl.
 try rewrite (N.mod_small k (2^32) KB);exists k;split;[repeat split;first[assumption|reflexivity]|]. split;[reflexivity|exact STOP].
Qed.
Lemma strcspn_restore_segment:forall s0 s (PRE0:span_pre s0) t1,strcspn_prepop s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f475,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & (MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) & AX & STOP).
 pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
 repeat x86_step;unfold strcspn_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl;rewrite SSI,SBX,(N.mod_small _ _ SPB).
 exists k;split;[exact MF|]. split;[repeat split;first[assumption|reflexivity]|]. split;[exact DF|exact STOP].
Qed.
