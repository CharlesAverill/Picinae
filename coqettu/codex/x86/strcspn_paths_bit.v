Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_byte_set_machine i386_string_span i386_span_stack strcspn_i386 strcspn_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strcspn_scan_bit_segment:forall s0 s t1,strcspn_scan_bit s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f4ca,s)::t1).
Proof.
 intros s0 s t1 (k & [(MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) REP] & AX & PREFIX & CX & NZ).
 set (c:=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)) in *.
 assert (CB:c<256) by (unfold c;apply getmem_bound).
 repeat x86_step.
 all: psimpl;csimpl.
 all: rewrite byte_set_index_machine,byte_set_shift_machine in BC.
 all: replace (byte_set_index c*4) with (4*byte_set_index c) in BC by (clear;lia).
 all: fold (span_table s0) in BC.
 - pose proof (proj1 (byte_set_lookup_zero (s V_MEM32) (span_table s0) (reject_member (s0 V_MEM32) (binary_arg2 s0)) c REP CB) BC) as MISS.
   unfold strcspn_table_done,span_frame;psimpl;exists (k+1);split.
   + split;[repeat split;first[assumption|reflexivity]|exact REP].
   + split.
     * generalize (cdecl_arg s0);clear;intro p;f_equal;lia.
     * apply string_span_prefix_advance;assumption.
 - pose proof (byte_set_lookup_nonzero (s V_MEM32) (span_table s0) (reject_member (s0 V_MEM32) (binary_arg2 s0)) c REP CB BC) as MATCH.
   unfold span_frame;psimpl;exists k;split;[repeat split;first[assumption|reflexivity]|].
   split;[exact AX|]. split;[exact PREFIX|right;exact MATCH].
Qed.
