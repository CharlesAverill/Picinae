(* Actual entry saves and first local-table-clear iteration setup. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_stack i386_binary_call i386_strings i386_byte_fill i386_byte_set.
From Picinae.coqettu.codex.x86 Require Import strspn_i386 i386_accept_span i386_accept_stack strspn_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strspn_entry_segment:forall s0 t,nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f5c0,s0)::t).
Proof.
 intros;repeat x86_step;unfold strspn_clear_setup,accept_span_table,accept_span_m2,accept_span_m1;psimpl;repeat split;reflexivity.
Qed.
Lemma strspn_clear_setup_segment:forall s0 s,models x86typctx s0 ->strspn_clear_setup s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f5c7,s)::t).
Proof.
 intros s0 s MDL (MEM & SP & AX & DI & BP & RD & WR & DF) t.
 pose proof (accept_span_above_read s0 (accept_span_m2 s0) 8 (accept_span_initial_frame s0) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (accept_span_m2 s0) (8+s0 R_ESP)=binary_arg2 s0) in ARG;unfold accept_span_table in SP.
 pose proof (accept_span_initial_saved s0 MDL) as INITIALSAVED;repeat x86_step;unfold strspn_clear;exists 0;split;[clear;lia|];split;[reflexivity|];split.
 - unfold strspn_frame;psimpl;elimstore;psimpl;split;[apply accept_span_initial_frame|];split;[exact INITIALSAVED|];repeat split;first[reflexivity|assumption].
 - psimpl;elimstore;psimpl;rewrite ARG;split;[exact AX|];split;[reflexivity|apply accept_table_prefix_empty].
Qed.
Lemma strspn_clear8_frame:forall s0 m k,k+8<=32 ->memory_region_frame m
 (setmem 32 LittleE 4 (setmem 32 LittleE 4 m (accept_span_table s0+k) 0) (accept_span_table s0+(k+4)) 0) (accept_span_table s0) 32.
Proof.
 intros s0 m k FIT;apply byte_fill_frame_store;[clear - FIT;lia|];apply byte_fill_frame_store;[clear - FIT;lia|];intros a n NO;reflexivity.
Qed.
