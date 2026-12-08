Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory i386_deep_stack.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386 strcspn_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strcspn_entry_segment:forall s0 (PRE0:span_pre s0) t1,
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f440,s0)::t1).
Proof.
 intros s0 PRE0 t1;repeat x86_step;unfold strcspn_initial,span_m1;psimpl.
 repeat split;try reflexivity;exact (proj1 (proj2 PRE0)).
Qed.
Lemma strcspn_pic_segment:forall s0 s t1,strcspn_initial s0 8 (span_m1 s0) s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f442,s)::t1).
Proof.
 intros s0 s t1 (MEM & SP & SI & DI & BP & RD & WR & DF).
 repeat x86_step;unfold strcspn_initial,span_m2;psimpl;repeat split;first[assumption|reflexivity].
Qed.
Lemma strcspn_setup_segment:forall s0 s (PRE0:span_pre s0) t1,strcspn_initial s0 8 (span_m2 s0) s /\s R_EBX=0x3f447 ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f447,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(MEM & SP & SI & DI & BP & RD & WR & DF) BX].
 assert (MF:span_memory_frame s0 (span_m2 s0)) by (apply span_stack_store_frame;[clear;lia|clear;lia|apply span_initial_frame]).
 assert (SAVED:span_saved s0 (span_m2 s0)) by (apply span_store_saved;[clear;lia|clear;lia|apply span_initial_saved;exact (proj1 PRE0)]).
 pose proof (span_above_read s0 (span_m2 s0) 8 MF ltac:(clear;lia)) as ARG.
 repeat x86_step;unfold strcspn_ready,span_frame;psimpl;rewrite ARG;fold (binary_arg2 s0).
 split.
 - split;[exact MF|]. split;[exact SAVED|]. repeat split;first[assumption|reflexivity].
 - reflexivity.
Qed.
