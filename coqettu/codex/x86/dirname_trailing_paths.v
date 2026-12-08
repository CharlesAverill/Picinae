(* Executed strlen result and read-only backwards trailing-slash scan. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_strings.
From Picinae.coqettu.codex.x86 Require Import dirname_i386 i386_pathname i386_path_stack i386_directory_span dirname_memory dirname_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma dirname_shape_start:forall s0 n,first_nul (s0 V_MEM32) (cdecl_arg s0) n ->0<n ->dirname_shape s0 n n.
Proof. intros;split;[exact H|];split;[clear - H0;lia|apply path_slash_suffix_initial]. Qed.
Lemma dirname_length_segment:forall s0 s,dirname_length_count s0 s ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46834,s)::t).
Proof.
 intros s0 s (NZ & BYTE & n & MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & AX & FIRST) t.
 assert (POS:0<n).
 { destruct (N.eq_dec n 0) as [ZERO|POS].
   - pose proof (proj2 (proj2 FIRST)) as END;rewrite ZERO,N.add_0_r in END;exact (False_rect _ (BYTE END)).
   - clear - POS;lia. }
 pose proof (path_above_read s0 (dirname_seed s0) 4 (path_m4_frame s0 _ _) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (dirname_seed s0) (4+s0 R_ESP)=cdecl_arg s0) in ARG.
 pose proof (proj1 FIRST) as BOUND;repeat x86_step;unfold dirname_trailing;split;[exact NZ|];exists n,n;psimpl;elimstore;psimpl.
 rewrite ARG,(msub_sub 32 n 1 ltac:(clear - POS;lia));rewrite (N.mod_small (n-1) (2^32)) by (clear - BOUND;lia).
 split;[apply dirname_shape_start;assumption|];abstract (unfold dirname_regs;repeat split;first[reflexivity|assumption]).
Qed.
Lemma dirname_trailing_segment:forall s0 s,path_pre s0 ->dirname_trailing s0 s ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x4683e,s)::t).
Proof.
 intros s0 s PRE [NZ (n & r & SHAPE & MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX & AX)] t.
 pose proof SHAPE as (FIRST & RANGE & SUFFIX).
 pose proof (dirname_seed_read s0 n (r-1) PRE NZ FIRST ltac:(clear - RANGE;lia)) as BYTE.
 repeat x86_step.
 all: rewrite BYTE in *.
 - apply N.eqb_eq in BC;unfold dirname_trailing_slash;split.
   + unfold dirname_trailing;split;[exact NZ|];exists n,r;split;[exact SHAPE|].
     unfold dirname_regs;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + psimpl;elimstore;psimpl;exact BC.
 - apply N.eqb_neq in BC;unfold dirname_scanning;split;[exact NZ|];exists n,r,(r-1);split;[exact SHAPE|];split;[exact BC|];split;[clear - RANGE;lia|];split.
   + apply directory_component_initial;[clear - RANGE;lia|exact BC].
   + unfold dirname_regs;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma dirname_trailing_slash_segment:forall s0 s,path_pre s0 ->dirname_trailing_slash s0 s ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46844,s)::t).
Proof.
 intros s0 s PRE [[NZ (n & r & SHAPE & MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX & AX)] SLASH] t.
 rewrite AX in SLASH;pose proof SHAPE as (FIRST & RANGE & SUFFIX);pose proof (proj1 FIRST) as BOUND.
 pose proof (path_m4_saved s0 0x46806 0x46834 (proj1 PRE)) as SAVED;fold (dirname_seed s0) in SAVED.
 repeat x86_step.
 - apply N.eqb_eq in BC;assert (ONE:r=1) by (clear - RANGE BC;lia).
   unfold dirname_restore;exists path_slash;psimpl;elimstore;psimpl;rewrite ?MEM;split.
   + right;right;left;split;[exact NZ|];exists n;split;[exact FIRST|];split;[clear - RANGE;lia|];split.
     * intros j J;destruct (N.eq_dec j 0) as [ZERO|NONZERO].
       -- rewrite ONE,N.sub_diag,N.add_0_r in SLASH;rewrite ZERO,N.add_0_r;exact SLASH.
       -- apply SUFFIX;clear - ONE J NONZERO;lia.
     * exact (conj eq_refl eq_refl).
   + split;[exact SAVED|];unfold dirname_regs;repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;assert (R:1<r) by (clear - RANGE BC;lia).
   unfold dirname_trailing;split;[exact NZ|];exists n,(r-1);split.
   + split;[exact FIRST|];split;[clear - RANGE R;lia|];apply path_slash_suffix_advance;try assumption;clear - R;lia.
   + unfold dirname_regs;psimpl;elimstore;psimpl;repeat split;try first[reflexivity|assumption].
     rewrite (msub_sub 32 (r-1) 1 ltac:(clear - R;lia));rewrite N.mod_small by (clear - RANGE BOUND;lia);reflexivity.
Qed.
