(* The actual two-word table-clear loop, with bounded local counter only. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_stack i386_binary_call i386_byte_fill i386_byte_set.
From Picinae.coqettu.codex.x86 Require Import strspn_i386 i386_accept_span i386_accept_stack strspn_support strspn_paths_initial.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strspn_clear_successor_fit:forall k,k+8<=32 ->k mod 8=0 ->k+8<32 ->k+16<=32.
Proof.
 intros k FIT MOD MORE;pose proof (N.div_mod k 8 ltac:(discriminate)) as DIV;rewrite MOD in DIV;clear - DIV FIT MORE;lia.
Qed.
Lemma strspn_clear_second_store:forall s0 m k,
 setmem 32 LittleE 4 m (accept_span_table s0+(k+4)) 0=setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 36+k) 0.
Proof.
 intros s0 m k;unfold accept_span_table.
 rewrite <-(setmem_mod_l 32 LittleE 4 m (msub 32 (s0 R_ESP) 40+(k+4)) 0).
 rewrite <-(setmem_mod_l 32 LittleE 4 m (msub 32 (s0 R_ESP) 36+k) 0);f_equal.
 replace 40 with (36+4) by reflexivity;rewrite msub_add_distr.
 replace (msub 32 (msub 32 (s0 R_ESP) 36) 4+(k+4)) with ((msub 32 (msub 32 (s0 R_ESP) 36) 4+4)+k) by (generalize (msub 32 (msub 32 (s0 R_ESP) 36) 4);intro p;clear;lia).
 rewrite <-(mp2_add_l (msub 32 (msub 32 (s0 R_ESP) 36) 4+4) k 32),msub_add,mp2_add_l;reflexivity.
Qed.
Lemma strspn_clear_loop_segment:forall s0 s,strspn_clear s0 s ->forall t,
 nextinv strspn_i386 (strspn_invs s0) strspn_exit false ((Addr 0x3f5cb,s)::t).
Proof.
 intros s0 s (k & FIT & MOD & F & AX & BX & PREFIX) t;unfold strspn_frame in F;destruct F as (MF & SAVED & SP & DI & BP & RD & WR & DF).
 pose proof (strspn_clear8_frame s0 (s V_MEM32) k FIT) as FRAME.
 pose proof (accept_span_table_store_frame s0 _ _ MF FRAME) as OUTER.
 pose proof (accept_table_preserves_saved s0 _ _ FRAME SAVED) as SAVE.
 pose proof (accept_table_clear8 (s V_MEM32) (accept_span_table s0) k FIT PREFIX) as FILL.
 rewrite strspn_clear_second_store in FRAME,OUTER,SAVE,FILL.
 assert (BOUND:k+8<2^32) by (clear - FIT;lia);repeat x86_step.
 all: psimpl;elimstore;psimpl.
 all: replace (8+k) with (k+8) in * by (clear;lia).
 all: try rewrite (N.mod_small (k+8) (2^32) BOUND) in *.
 all: replace (k+accept_span_table s0) with (accept_span_table s0+k) in * by apply N.add_comm.
 all: replace (4+k+accept_span_table s0) with (accept_span_table s0+(k+4)) in * by (generalize (accept_span_table s0);intro p;clear;lia).
 - unfold strspn_clear;exists (k+8);split;
   [replace (k+8+8) with (k+16) by (clear;lia);apply strspn_clear_successor_fit;[exact FIT|exact MOD|apply N.ltb_lt;exact BC]|];split;
   [rewrite N.add_mod by (clear;lia);rewrite MOD;reflexivity|];split;
   [unfold strspn_frame;psimpl;split;[exact OUTER|];split;[exact SAVE|];repeat split;first[reflexivity|assumption]|];
   split;[reflexivity|];split;[exact BX|exact FILL].
 - apply N.ltb_ge in BC;assert (FULL:k+8=32) by (clear - FIT BC;lia).
 unfold strspn_empty_table,strspn_frame;psimpl;split.
   + split;[exact OUTER|];split;[exact SAVE|];repeat split;first[reflexivity|assumption].
   + split;[exact BX|];apply accept_table_cleared_rep;rewrite FULL in FILL;exact FILL.
Qed.
