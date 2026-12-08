Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_decimal i386_strings i386_binary_call i386_memory.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386 strcspn_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strcspn_branch_segment:forall s0 s (PRE0:span_pre s0) t1,strcspn_ready s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f454,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) SI].
 pose proof (span_reject_read s0 (s V_MEM32) 0 PRE0 MF ltac:(intros i I;clear - I;lia)) as READ.
 rewrite N.add_0_r in READ.
 repeat x86_step;psimpl;rewrite ?READ in *;csimpl.
 all: try (replace (2^8) with 256 in BC by reflexivity;rewrite (decimal_sign_low_byte _ (getmem_bound 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0))) in BC).
 - unfold strcspn_ready,span_frame;psimpl;split;[split;[repeat split;first[assumption|reflexivity]|reflexivity]|].
   split;[reflexivity|left;exact BC].
 - assert (PREFIX:nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) 1).
   { intros i I;assert (i=0) by (clear - I;lia);subst i;rewrite N.add_0_r;exact BC. }
   pose proof (span_reject_read s0 (s V_MEM32) 1 PRE0 MF PREFIX) as READ1.
   unfold strcspn_ready,span_frame;psimpl;split;[split;[repeat split;first[assumption|reflexivity]|reflexivity]|].
   split;[reflexivity|right;rewrite <-READ1;rewrite N.add_comm;exact BC0].
 - unfold span_frame;psimpl;split;[repeat split;first[assumption|reflexivity]|reflexivity].
Qed.
