(* Executed backwards basename scan, separator return and full ABI restore. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_strings.
From Picinae.coqettu.codex.x86 Require Import basename_i386 i386_pathname i386_path_stack basename_memory basename_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma path_previous_byte:forall m p b,0<b ->getmem 32 LittleE 1 m (msub 32 p 1+b)=getmem 32 LittleE 1 m (p+(b-1)).
Proof.
 intros m p b B;rewrite <-getmem_mod_l at 1;rewrite <-add_msub_swap,(N.add_comm p b),add_msub_swap.
 rewrite (msub_sub 32 b 1 ltac:(clear - B;lia)),mp2_add_l,getmem_mod_l;rewrite N.add_comm;reflexivity.
Qed.
Lemma basename_scan_segment:forall s0 s,path_pre s0 ->basename_scanning s0 s ->forall t,
 nextinv basename_linked (basename_invs s0) basename_exit false ((Addr 0x467e3,s)::t).
Proof.
 intros s0 s PRE [NZ (n & r & b & TRIM & STOP & FIT & SCAN & (SP & BX & SI & DI & BP & RD & WR & DF) & DX & AX)] t.
 pose proof TRIM as (FIRST & RANGE & SUFFIX & MEMORY);pose proof (proj1 FIRST) as BOUND.
 pose proof (basename_trim_slot s0 (s V_MEM32) n r 4 PRE NZ TRIM ltac:(clear;lia)) as SAVED.
 unfold basename_seed in SAVED;rewrite (path_m4_saved s0 _ _ (proj1 PRE)) in SAVED.
 repeat x86_step.
 - apply N.eqb_eq in BC.
   assert (COMP:path_component (s0 V_MEM32) (cdecl_arg s0) r 0).
   { apply path_component_scan_stop;[rewrite <-BC;exact FIT|rewrite <-BC;exact SCAN|left;reflexivity]. }
   unfold basename_restore;exists (cdecl_arg s0);psimpl;elimstore;psimpl;split.
   + right;split;[exact NZ|];exists n,r,0;split;[exact TRIM|];split;[exact STOP|];split;[exact COMP|].
     rewrite N.add_0_r,N.mod_small;[reflexivity|unfold cdecl_arg;apply getmem_bound].
   + split;[exact SAVED|];unfold basename_regs;repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;assert (POS:0<b) by (clear - BC;lia).
   rewrite (path_previous_byte _ _ b POS) in BC0.
   rewrite (basename_trim_read s0 (s V_MEM32) n r (b-1) PRE NZ TRIM ltac:(clear - POS FIT;lia)) in BC0.
   apply N.eqb_eq in BC0;unfold basename_restore;exists ((cdecl_arg s0+b) mod 2^32);psimpl;elimstore;psimpl.
   replace (b+cdecl_arg s0) with (cdecl_arg s0+b) by (clear;lia);split.
   + right;split;[exact NZ|];exists n,r,b;split;[exact TRIM|];split;[exact STOP|];split;[apply path_component_scan_stop;[exact FIT|exact SCAN|right;exact BC0]|reflexivity].
   + split;[exact SAVED|];unfold basename_regs;repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;assert (POS:0<b) by (clear - BC;lia).
   rewrite (path_previous_byte _ _ b POS) in BC0.
   rewrite (basename_trim_read s0 (s V_MEM32) n r (b-1) PRE NZ TRIM ltac:(clear - POS FIT;lia)) in BC0.
   apply N.eqb_neq in BC0;unfold basename_scanning;split;[exact NZ|];exists n,r,(b-1);split;[exact TRIM|];split;[exact STOP|];split;[clear - FIT;lia|];split.
   + apply path_component_scan_advance;assumption.
   + unfold basename_regs;psimpl;elimstore;psimpl;repeat split;try first[reflexivity|assumption].
     rewrite (msub_sub 32 b 1 ltac:(clear - POS;lia));rewrite N.mod_small by (clear - FIT RANGE BOUND;lia);reflexivity.

Qed.
Lemma basename_restore_segment:forall s0 s,path_pre s0 ->basename_restore s0 s ->forall t,
 nextinv basename_linked (basename_invs s0) basename_exit false ((Addr 0x467a2,s)::t).
Proof.
 intros s0 s PRE (ret & RESULT & SAVED & (SP & BX & SI & DI & BP & RD & WR & DF) & AX) t.
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND;repeat x86_step.
 unfold basename_post;exists ret;unfold cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite SAVED,(N.mod_small _ _ BOUND).
 repeat split;first[exact RESULT|reflexivity|assumption].
Qed.
