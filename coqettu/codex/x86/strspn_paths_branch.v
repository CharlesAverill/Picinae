(* Actual empty/singleton/general accept-set branches in original memory. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_strings i386_byte_set i386_string_span i386_span_transport.
From Picinae.coqettu.codex.x86 Require Import strspn_i386 i386_accept_span i386_accept_stack strspn_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strspn_empty_branch_segment:forall s0 s,accept_span_pre s0 ->strspn_empty_table s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f5e2,s)::t).
Proof.
 intros s0 s PRE [(MF & SAVED & SP & DI & BP & RD & WR & DF) [BX REP]] t.
 pose proof (accept_span_accept_reads s0 (s V_MEM32) PRE MF 0 ltac:(intros i I;clear - I;lia)) as READ;rewrite N.add_0_r in READ.
 repeat x86_step.
 all: try rewrite (N.add_comm 1 (binary_arg2 s0)) in *;rewrite READ in *.
 - apply N.eqb_eq in BC;unfold strspn_restore;exists 0;split.
   + unfold strspn_frame;psimpl;split;[exact MF|];split;[exact SAVED|];repeat split;first[assumption|reflexivity].
   + split;[reflexivity|];apply accept_empty_stop;exact BC.
 - apply N.eqb_neq in BC;unfold strspn_nonempty,strspn_empty_table,strspn_frame;psimpl.
   split;[split;[split;[exact MF|];split;[exact SAVED|];repeat split;first[assumption|reflexivity]|exact (conj eq_refl REP)]|].
   unfold strspn_char;exact (conj eq_refl BC).
Qed.
Lemma strspn_nonempty_branch_segment:forall s0 s,accept_span_pre s0 ->strspn_nonempty s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f5eb,s)::t).
Proof.
 intros s0 s PRE [[(MF & SAVED & SP & DI & BP & RD & WR & DF) [BX REP]] [CX NZ]] t.
 assert (PREFIX:nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) 1).
 { intros i I;assert (i=0) by (clear - I;lia);subst i;rewrite N.add_0_r;exact NZ. }
 pose proof (accept_span_accept_reads s0 (s V_MEM32) PRE MF 1 PREFIX) as READ.
 pose proof (getmem_bound 32 LittleE 4 (s0 V_MEM32) (8+s0 R_ESP)) as QBOUND.
 repeat x86_step.
 all: try rewrite (N.add_comm 1 (binary_arg2 s0)) in *;rewrite READ in *.
 - apply N.eqb_eq in BC;unfold strspn_single_setup,strspn_single,strspn_frame;psimpl;split.
   + split;[exact MF|];split;[exact SAVED|];repeat split;first[assumption|reflexivity].
   + split;[split;[exact NZ|rewrite N.add_comm;exact BC]|exact CX].
 - unfold strspn_build;exists 0;split.
   + unfold strspn_frame;psimpl;split;[exact MF|];split;[exact SAVED|];repeat split;first[assumption|reflexivity].
   + psimpl;split;[apply eq_sym,N.mod_small;unfold binary_arg2;apply getmem_bound|];split;[exact NZ|];split.
     * intros i I;clear - I;lia.
     * intros c C;rewrite (REP c C);split;[intro F;contradiction|intro MEMBER;exact (reject_prefix_empty (s0 V_MEM32) (binary_arg2 s0) c MEMBER)].
Qed.
