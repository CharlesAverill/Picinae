(* Actual accept-byte load, membership insertion and executed terminating NUL. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_byte_set i386_byte_set_machine i386_string_span i386_span_transport.
From Picinae.coqettu.codex.x86 Require Import strspn_i386 i386_accept_span i386_accept_stack strspn_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strspn_build_load_segment:forall s0 s,accept_span_pre s0 ->strspn_build s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f600,s)::t).
Proof.
 intros s0 s PRE (r & (MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) & BX & FIRST & PREFIX & REP) t.
 pose proof (accept_span_accept_reads s0 (s V_MEM32) PRE MF r PREFIX) as READ;repeat x86_step.
 all: psimpl;rewrite ?getmem_mod_l in *;rewrite ?READ in *;csimpl.
 - unfold strspn_table_done,strspn_frame;psimpl;split;[repeat split;first[assumption|reflexivity]|];split;[exact FIRST|].
   apply (byte_set_complete_membership (s0 V_MEM32) (binary_arg2 s0) r (accept_span_table s0) (s V_MEM32));assumption.
 - unfold strspn_insert,strspn_frame;psimpl;exists r;split;[repeat split;first[assumption|reflexivity]|];split;[first[reflexivity|exact BX]|];split;[exact FIRST|];split;[exact PREFIX|];split;[exact REP|];exact (conj eq_refl BC).
Qed.
Lemma strspn_insert_segment:forall s0 s,strspn_insert s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f607,s)::t).
Proof.
 intros s0 s (r & (MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) & BX & FIRST & PREFIX & REP & CX & NZ) t.
 set (c:=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+r)) in *;assert (CB:c<256) by (unfold c;apply getmem_bound).
 repeat x86_step;unfold strspn_build,strspn_frame;psimpl.
 rewrite byte_set_index_machine,byte_set_shift_machine.
 replace (byte_set_index c*4) with (4*byte_set_index c) by (clear;lia).
 fold (accept_span_table s0);fold (byte_set_insert (s V_MEM32) (accept_span_table s0) c).
 exists (r+1);split.
 - split;[apply accept_span_insert_frame;assumption|];split;[apply accept_span_insert_saved;[exact CB|split;assumption]|];repeat split;first[assumption|reflexivity].
 - split.
   + generalize (binary_arg2 s0);clear;intro q;f_equal;lia.
   + split;[exact FIRST|];split;[apply prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;exact NZ]|apply reject_prefix_table_advance;exact REP].
Qed.
