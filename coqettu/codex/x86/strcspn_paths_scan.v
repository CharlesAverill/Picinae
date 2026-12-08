Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386 strcspn_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strcspn_scan_setup_segment:forall s0 s t1,strcspn_table_done s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f4e4,s)::t1).
Proof.
 intros s0 s t1 [(MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) REP].
 pose proof (span_above_read s0 (s V_MEM32) 4 MF ltac:(clear;lia)) as INPUT.
 repeat x86_step;unfold strcspn_scan,strcspn_table_done,span_frame;psimpl;rewrite INPUT;fold (cdecl_arg s0).
 exists 0;split;[split;[repeat split;first[assumption|reflexivity]|exact REP]|]. split.
 - rewrite N.add_0_r;apply eq_sym,N.mod_small;unfold cdecl_arg;apply getmem_bound.
 - intros i I;clear - I;lia.
Qed.
Lemma strcspn_scan_load_segment:forall s0 s (PRE0:span_pre s0) t1,strcspn_scan s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f4c3,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & [(MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) REP] & AX & PREFIX).
 pose proof (span_input_read s0 (s V_MEM32) k PRE0 MF (string_span_prefix_nonzero _ _ _ _ PREFIX)) as READ.
 repeat x86_step;psimpl;rewrite ?getmem_mod_l in *;rewrite ?READ in *;csimpl.
 - unfold strcspn_stop,span_frame;psimpl;exists k;split;[repeat split;first[assumption|reflexivity]|].
   split;[reflexivity|split;[exact PREFIX|left;exact BC]].
 - unfold strcspn_scan_bit,strcspn_table_done,span_frame;psimpl;exists k;split;[split;[repeat split;first[assumption|reflexivity]|exact REP]|].
   split;[reflexivity|]. split;[exact PREFIX|]. split;[reflexivity|exact BC].
Qed.
