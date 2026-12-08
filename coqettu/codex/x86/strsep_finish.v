(* Stop-byte test, conditional NUL, next pointer and full saved-register restore. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_calls i386_span_outer i386_string_span i386_strings.
From Picinae.coqettu.codex.x86 Require Import strsep_i386 strsep_memory strsep_result strsep_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strsep_written_state s0 seed k s:=s V_MEM32=strsep_updates s0 k seed /\s R_ESP=msub 32 (s0 R_ESP) 12 /\s R_ESI=strsep_input s0 /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Lemma strsep_written_restore:forall s0 seed k s,strsep_pre s0 ->strsep_input s0<>0 ->span_outer_memory_frame s0 seed ->strsep_saved s0 seed ->
 string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k ->strsep_written_state s0 seed k s ->strsep_restore s0 s.
Proof.
 intros s0 seed k s PRE NZ FRAME SAVED STOP (MEM & SP & SI & DI & BP & RD & WR & DF).
 unfold strsep_restore;rewrite MEM;split.
 - right;split;[exact NZ|];exists seed,k;exact (conj FRAME (conj SAVED (conj STOP eq_refl))).
 - split;[apply strsep_updates_saved;assumption|];repeat split;try assumption.
   rewrite DF;symmetry;exact (proj1 ((proj2 (proj2 PRE)) NZ)).
Qed.
Lemma strsep_nul_above:forall s0 k m off,strsep_pre s0 ->strsep_input s0<>0 ->string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k ->off<=12 ->
 getmem 32 LittleE 4 (setmem 32 LittleE 1 m (strsep_input s0+k) 0) (off+s0 R_ESP)=getmem 32 LittleE 4 m (off+s0 R_ESP).
Proof. intros;apply getmem_noverlap;apply strsep_protected_above;[apply strsep_stop_protected;assumption|assumption]. Qed.
Lemma strsep_output_segment:forall s0 s,strsep_pre s0 ->strsep_count s0 s ->forall t,
 nextinv strsep_linked (strsep_invs s0) strsep_exit false ((Addr 0x7640e,s)::t).
Proof.
 intros s0 s PRE [NZ (k & F & AX & STOP)] t;unfold strsep_after_frame in F;destruct F as (MF & SAVED & SP & SI & BX & DI & BP & RD & WR & DF).
 pose proof (span_outer_above_read s0 (s V_MEM32) 4 MF ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (s V_MEM32) (4+s0 R_ESP)=cdecl_arg s0) in ARG.
 pose proof (strsep_seed_prefix_reads s0 (s V_MEM32) PRE NZ MF) as [INPUT REJECT].
 pose proof (INPUT k (string_span_prefix_nonzero _ _ _ _ (proj1 STOP))) as BYTE;repeat x86_step.
 all: replace (k+strsep_input s0) with (strsep_input s0+k) in * by (clear;lia).
 all: rewrite BYTE in *.
 all: unfold strsep_restore;psimpl;elimstore;psimpl.
 all: try rewrite (strsep_nul_above s0 k (s V_MEM32) 4 PRE NZ STOP ltac:(clear;lia)).
 all: rewrite ARG.
 all: match goal with |- strsep_result ?orig ?m /\ _ =>
   assert (EQ:m=strsep_updates orig k (s V_MEM32)) by (unfold strsep_updates,strsep_cut_memory,strsep_next;rewrite BC;first[reflexivity|rewrite ?setmem_mod_r;f_equal;generalize (strsep_input s0);intro p;clear;lia]);rewrite EQ end.
 all: split;[right;split;[exact NZ|];exists (s V_MEM32),k;exact (conj MF (conj SAVED (conj STOP eq_refl)))|].
 all: split;[apply strsep_updates_saved;assumption|].
 all: repeat split;try reflexivity;try assumption.
 all: rewrite DF;symmetry;exact (proj1 ((proj2 (proj2 PRE)) NZ)).
Qed.
Lemma strsep_restore_segment:forall s0 s,strsep_pre s0 ->strsep_restore s0 s ->forall t,
 nextinv strsep_linked (strsep_invs s0) strsep_exit false ((Addr 0x76426,s)::t).
Proof.
 intros s0 s PRE (RESULT & [SAVEDSI SAVEDBX] & SP & SI & DI & BP & RD & WR & DF) t.
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND;repeat x86_step.
 unfold strsep_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite SAVEDSI,SAVEDBX,(N.mod_small _ _ BOUND).
 repeat split;first[exact RESULT|reflexivity|assumption].
Qed.
