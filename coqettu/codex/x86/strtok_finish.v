(* Second stop-byte test, exact conditional writes and saved-register restore. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_calls i386_span_outer i386_span_transport i386_string_span i386_strings.
From Picinae.coqettu.codex.x86 Require Import strtok_i386 i386_token_span strtok_memory strtok_second_memory strtok_result strtok_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strtok_output_segment:forall s0 s,strtok_pre s0 ->strtok_token_count s0 s ->forall t,
 nextinv strtok_linked (strtok_invs s0) strtok_exit false ((Addr 0x7646a,s)::t).
Proof.
 intros s0 s PRE [NZ (skip & count & F & AX & TOKEN)] t;destruct F as (MF & SAVED & SP & SI & BX & DI & BP & RD & WR & DF).
 pose proof (strtok_suffix_reads s0 skip (s V_MEM32) PRE NZ (proj1 TOKEN) MF) as INPUT.
 pose proof (INPUT count (string_span_prefix_nonzero _ _ _ _ (proj1 (proj2 (proj2 TOKEN))))) as BYTE.
 repeat x86_step.
 all: replace (count+strtok_token s0 skip) with (strtok_token s0 skip+count) in * by (clear;lia).
 all: rewrite BYTE in *.
 all: unfold strtok_restore;exists (strtok_token s0 skip);psimpl;elimstore;psimpl.
 all: match goal with |- strtok_result ?orig ?ret ?m /\ _ =>
   assert (EQ:m=strtok_updates orig skip count (s V_MEM32)) by
    (unfold strtok_updates,strtok_cut_memory,strtok_next,strtok_end;rewrite BC;rewrite ?setmem_mod_l;first[reflexivity|rewrite ?setmem_mod_r;f_equal;generalize (strtok_token s0 skip);intro p;clear;lia]);rewrite EQ end.
 all: split;[right;right;split;[exact NZ|];exists (s V_MEM32),skip,count;exact (conj MF (conj SAVED (conj TOKEN (conj eq_refl eq_refl))))|].
 all: split;[apply strtok_updates_saved;assumption|].
 all: repeat split;try reflexivity;try assumption.
 all: rewrite DF;symmetry;exact (proj1 ((proj2 (proj2 PRE)) NZ)).
Qed.
Lemma strtok_restore_segment:forall s0 s,strtok_pre s0 ->strtok_restore s0 s ->forall t,
 nextinv strtok_linked (strtok_invs s0) strtok_exit false ((Addr 0x76480,s)::t).
Proof.
 intros s0 s PRE (ret & RESULT & [SAVEDSI SAVEDBX] & SP & SI & DI & BP & RD & WR & DF) t.
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND;repeat x86_step.
 unfold strtok_post;exists ret;unfold cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite SAVEDSI,SAVEDBX,(N.mod_small _ _ BOUND).
 repeat split;first[exact RESULT|reflexivity|assumption].
Qed.
