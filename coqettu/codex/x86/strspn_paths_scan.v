(* Actual original-input byte loads and bitset-controlled first nonmember stop. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_byte_set i386_byte_set_machine i386_string_span i386_span_transport.
From Picinae.coqettu.codex.x86 Require Import strspn_i386 i386_accept_span i386_accept_stack strspn_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strspn_scan_setup_segment:forall s0 s,strspn_table_done s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f662,s)::t).
Proof.
 intros s0 s [(MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) [FIRST REP]] t.
 pose proof (accept_span_above_read s0 (s V_MEM32) 4 MF ltac:(clear;lia)) as ARG;repeat x86_step.
 unfold strspn_scan,strspn_table_done,strspn_frame;psimpl;rewrite ARG;fold (cdecl_arg s0);exists 0.
 split;[split;[repeat split;first[assumption|reflexivity]|exact (conj FIRST REP)]|];split.
 - rewrite N.add_0_r;apply eq_sym,N.mod_small;unfold cdecl_arg;apply getmem_bound.
 - intros i I;clear - I;lia.
Qed.
Lemma strspn_scan_load_segment:forall s0 s,accept_span_pre s0 ->strspn_scan s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f643,s)::t).
Proof.
 intros s0 s PRE (k & [(MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) [FIRST REP]] & AX & PREFIX) t.
 pose proof (accept_span_input_reads s0 (s V_MEM32) PRE MF FIRST k (accept_span_nonzero _ _ _ _ PREFIX)) as READ;repeat x86_step.
 all: psimpl;rewrite ?getmem_mod_l in *;rewrite ?READ in *;csimpl.
 - unfold strspn_stop,strspn_frame;psimpl;exists k;split;[repeat split;first[assumption|reflexivity]|];split;[first[reflexivity|exact AX]|];split;[exact PREFIX|].
   intros (i & P & E & NZ);exact (NZ BC).
 - unfold strspn_scan_bit,strspn_table_done,strspn_frame;psimpl;exists k;split;[split;[repeat split;first[assumption|reflexivity]|exact (conj FIRST REP)]|].
   split;[first[reflexivity|exact AX]|];split;[exact PREFIX|];exact (conj eq_refl BC).
Qed.
Lemma strspn_scan_bit_segment:forall s0 s,strspn_scan_bit s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f64a,s)::t).
Proof.
 intros s0 s (k & [(MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) [FIRST REP]] & AX & PREFIX & CX & NZ) t.
 set (c:=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)) in *;assert (CB:c<256) by (unfold c;apply getmem_bound).
 repeat x86_step.
 all: psimpl;csimpl;rewrite byte_set_index_machine,byte_set_shift_machine in BC.
 all: replace (byte_set_index c*4) with (4*byte_set_index c) in BC by (clear;lia).
 all: fold (accept_span_table s0) in BC.
 - pose proof (proj1 (byte_set_lookup_zero (s V_MEM32) (accept_span_table s0) (reject_member (s0 V_MEM32) (binary_arg2 s0)) c REP CB) BC) as MISS.
   unfold strspn_stop,strspn_frame;psimpl;exists k;split;[repeat split;first[assumption|reflexivity]|];split;[exact AX|exact (conj PREFIX MISS)].
 - pose proof (byte_set_lookup_nonzero (s V_MEM32) (accept_span_table s0) (reject_member (s0 V_MEM32) (binary_arg2 s0)) c REP CB BC) as MEMBER.
   unfold strspn_scan,strspn_table_done,strspn_frame;psimpl;exists (k+1);split;[split;[repeat split;first[assumption|reflexivity]|exact (conj FIRST REP)]|];split.
   + generalize (cdecl_arg s0);clear;intro p;f_equal;lia.
   + apply accept_span_prefix_advance;assumption.
Qed.
