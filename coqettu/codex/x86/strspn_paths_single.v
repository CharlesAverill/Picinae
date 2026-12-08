(* Actual singleton-accept scan, including first mismatch/NUL in original memory. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_string_span i386_span_transport.
From Picinae.coqettu.codex.x86 Require Import strspn_i386 i386_accept_span i386_accept_stack strspn_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strspn_equal_prefix_nonzero:forall s0 k,strspn_char s0<>0 ->
 (forall i,i<k ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+i)=strspn_char s0) ->nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k.
Proof. intros s0 k NZ PREFIX i I;rewrite PREFIX by exact I;exact NZ. Qed.
Lemma strspn_single_prefix_member:forall s0 k,strspn_single s0 ->
 (forall i,i<k ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+i)=strspn_char s0) ->accept_span_prefix (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Proof.
 intros s0 k [NZ ZERO] PREFIX i I;apply (proj2 (reject_singleton (s0 V_MEM32) (binary_arg2 s0) ZERO NZ _));apply PREFIX;exact I.
Qed.
Lemma strspn_single_setup_segment:forall s0 s,strspn_single_setup s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f631,s)::t).
Proof.
 intros s0 s [(MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) [SINGLE CX]] t.
 pose proof (accept_span_above_read s0 (s V_MEM32) 4 MF ltac:(clear;lia)) as ARG;repeat x86_step.
 unfold strspn_single_scan,strspn_single_setup,strspn_frame;psimpl;rewrite ARG;fold (cdecl_arg s0);exists 0.
 split;[split;[repeat split;first[assumption|reflexivity]|exact (conj SINGLE CX)]|];split.
 - rewrite N.add_0_r;apply eq_sym,N.mod_small;unfold cdecl_arg;apply getmem_bound.
 - intros i I;clear - I;lia.
Qed.
Lemma strspn_single_load_segment:forall s0 s,accept_span_pre s0 ->strspn_single_scan s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f623,s)::t).
Proof.
 intros s0 s PRE (k & [(MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) [[NZ ZERO] CX]] & AX & PREFIX) t.
 pose proof (strspn_equal_prefix_nonzero s0 k NZ PREFIX) as BEFORE.
 pose proof (accept_span_input_reads s0 (s V_MEM32) PRE MF NZ k BEFORE) as READ;
 assert (CHARBOUND:strspn_char s0<2^8) by (unfold strspn_char;apply getmem_bound);repeat x86_step.
 all: psimpl;rewrite ?getmem_mod_l in *;rewrite ?READ in *;csimpl;try rewrite (N.mod_small _ _ CHARBOUND) in BC.
 - unfold strspn_single_advance,strspn_single_setup,strspn_frame;psimpl;exists k;split;[split;[repeat split;first[assumption|reflexivity]|exact (conj (conj NZ ZERO) eq_refl)]|];split;[first[reflexivity|exact AX]|].
   intros i I;destruct (N.lt_ge_cases i k) as [LT|GE];[apply PREFIX;exact LT|replace i with k by (clear - I GE;lia);first[exact BC|symmetry;exact BC]].
 - unfold strspn_stop,strspn_frame;psimpl;exists k;split;[repeat split;first[assumption|reflexivity]|];split;[first[reflexivity|exact AX]|];split.
   + apply strspn_single_prefix_member;[exact (conj NZ ZERO)|exact PREFIX].
   + intro MEMBER;apply (proj1 (reject_singleton (s0 V_MEM32) (binary_arg2 s0) ZERO NZ _)) in MEMBER;apply BC;symmetry;exact MEMBER.
Qed.
Lemma strspn_single_advance_segment:forall s0 s,strspn_single_advance s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f620,s)::t).
Proof.
 intros s0 s (k & [(MF & [SSI SBX] & SP & DI & BP & RD & WR & DF) [SINGLE CX]] & AX & PREFIX) t;repeat x86_step.
 unfold strspn_single_scan,strspn_single_setup,strspn_frame;psimpl;exists (k+1);split;[split;[repeat split;first[assumption|reflexivity]|exact (conj SINGLE CX)]|];split;[|exact PREFIX].
 generalize (cdecl_arg s0);clear;intro p;f_equal;lia.
Qed.
