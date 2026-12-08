(* Actual strlen result and backwards trailing-slash deletion loop. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_strings i386_span_transport.
From Picinae.coqettu.codex.x86 Require Import basename_i386 i386_pathname i386_path_stack basename_memory basename_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma basename_length_segment:forall s0 s,basename_length_count s0 s ->forall t,
 nextinv basename_linked (basename_invs s0) basename_exit false ((Addr 0x467b4,s)::t).
Proof.
 intros s0 s (NZ & BYTE & n & MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & AX & FIRST) t.
 assert (POS:0<n).
 { destruct (N.eq_dec n 0) as [ZERO|POS].
   - pose proof (proj2 (proj2 FIRST)) as END;rewrite ZERO,N.add_0_r in END;exact (False_rect _ (BYTE END)).
   - clear - POS;lia. }
 pose proof (path_above_read s0 (basename_seed s0) 4 (path_m4_frame s0 _ _) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (basename_seed s0) (4+s0 R_ESP)=cdecl_arg s0) in ARG.
 pose proof (proj1 FIRST) as BOUND;repeat x86_step;unfold basename_trimming;split;[exact NZ|];exists n,n;psimpl;elimstore;psimpl.
 rewrite ARG,(msub_sub 32 n 1 ltac:(clear - POS;lia));rewrite (N.mod_small (n-1) (2^32)) by (clear - BOUND;lia).
 split;[apply basename_trim_start;assumption|];unfold basename_regs;repeat split;first[reflexivity|assumption].
Qed.
Lemma basename_single_component:forall s0 m n,path_pre s0 ->cdecl_arg s0<>0 ->basename_trim s0 m n 1 ->
 basename_result s0 (cdecl_arg s0) m.
Proof.
 intros s0 m n PRE NZ TRIM;right;split;[exact NZ|];exists n,1,0;split;[exact TRIM|];split;[left;reflexivity|];split.
 - apply path_component_scan_stop;[clear;lia|apply path_component_scan_initial;[clear;lia|left;reflexivity]|left;reflexivity].
 - rewrite N.add_0_r,N.mod_small;[reflexivity|unfold cdecl_arg;apply getmem_bound].
Qed.
Lemma basename_trim_segment:forall s0 s,path_pre s0 ->basename_trimming s0 s ->forall t,
 nextinv basename_linked (basename_invs s0) basename_exit false ((Addr 0x467be,s)::t).
Proof.
 intros s0 s PRE [NZ (n & r & TRIM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX & AX)] t.
 pose proof TRIM as (FIRST & RANGE & SUFFIX & MEMORY).
 pose proof (proj1 FIRST) as BOUND.
 pose proof (basename_trim_read s0 (s V_MEM32) n r (r-1) PRE NZ TRIM ltac:(clear - RANGE;lia)) as BYTE.
 pose proof (basename_trim_slot s0 (s V_MEM32) n r 4 PRE NZ TRIM ltac:(clear;lia)) as SAVED.
 unfold basename_seed in SAVED;rewrite (path_m4_saved s0 _ _ (proj1 PRE)) in SAVED.
 repeat x86_step.
 all: try rewrite BYTE in *.
 - apply N.eqb_eq in BC;assert (ONE:r=1) by (clear - RANGE BC;lia);subst r.
   unfold basename_restore;exists (cdecl_arg s0);psimpl;elimstore;psimpl.
   split;[apply (basename_single_component s0 (s V_MEM32) n PRE NZ TRIM)|];split;[exact SAVED|];unfold basename_regs;repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;apply N.eqb_eq in BC0.
   assert (R:1<r) by (clear - RANGE BC;lia).
   pose proof (basename_trim_step s0 (s V_MEM32) n r PRE NZ TRIM R) as STEP.
   unfold basename_trimming;split;[exact NZ|];exists n,(r-1);psimpl;elimstore;psimpl.
   split;[apply STEP;rewrite BYTE;exact BC0|];split.
   + unfold basename_regs;repeat split;first[reflexivity|assumption].
   + split;[reflexivity|rewrite msub_sub by (clear - R;lia);rewrite N.mod_small by (clear - RANGE BOUND;lia);reflexivity].

 - apply N.eqb_neq in BC;apply N.eqb_neq in BC0.
   unfold basename_scanning;split;[exact NZ|];exists n,r,(r-1);split;[exact TRIM|];split;[right;exact BC0|];split;[clear - RANGE;lia|];split.
   + apply path_component_scan_initial;[clear - RANGE;lia|right;exact BC0].
   + unfold basename_regs;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].

Qed.
