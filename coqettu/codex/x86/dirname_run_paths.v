(* Actual separator-run scan, root return and one final separator NUL. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_strings.
From Picinae.coqettu.codex.x86 Require Import dirname_i386 i386_pathname i386_path_stack i386_directory_span dirname_memory dirname_result dirname_support dirname_cut_machine.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma dirname_run_segment:forall s0 s,path_pre s0 ->dirname_run_scanning s0 s ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46863,s)::t).
Proof.
 intros s0 s PRE [NZ (n & r & sep & cursor & SHAPE & SEP & RUN & MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX & AX)] t.
 pose proof SHAPE as (FIRST & RANGE & SUFFIX);pose proof SEP as (FIT & SLASH & SCAN);pose proof RUN as [CUR RUNSLASH].
 pose proof (dirname_seed_read s0 n cursor PRE NZ FIRST ltac:(clear - CUR FIT RANGE;lia)) as BYTE.
 repeat x86_step.
 all: rewrite BYTE in *.
 - apply N.eqb_eq in BC;unfold dirname_run_slash;split.
   + unfold dirname_run_scanning;split;[exact NZ|];exists n,r,sep,cursor;split;[exact SHAPE|];split;[exact SEP|];split;[exact RUN|].
     unfold dirname_regs;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + psimpl;elimstore;psimpl;exact BC.
 - apply N.eqb_neq in BC;unfold dirname_cut_ready;split.
   + unfold dirname_run_scanning;split;[exact NZ|];exists n,r,sep,cursor;split;[exact SHAPE|];split;[exact SEP|];split;[exact RUN|].
     unfold dirname_regs;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + psimpl;elimstore;psimpl;exact BC.
Qed.
Lemma dirname_run_slash_segment:forall s0 s,path_pre s0 ->dirname_run_slash s0 s ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46869,s)::t).
Proof.
 intros s0 s PRE [[NZ (n & r & sep & cursor & SHAPE & SEP & RUN & MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX & AX)] SLASHCUR] t.
 rewrite AX in SLASHCUR;pose proof SHAPE as (FIRST & RANGE & SUFFIX);pose proof SEP as (FIT & SLASH & SCAN);pose proof RUN as [CUR RUNSLASH].
 pose proof (proj1 FIRST) as BOUND.
 pose proof (path_m4_saved s0 0x46806 0x46834 (proj1 PRE)) as SAVED;fold (dirname_seed s0) in SAVED.
 repeat x86_step.
 - apply N.eqb_eq in BC.
   assert (ROOT:forall j,j<=sep ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j)=47).
   { apply directory_run_root;[rewrite <-BC;exact RUN|rewrite BC,N.add_0_r in SLASHCUR;exact SLASHCUR]. }
   unfold dirname_restore;exists path_slash;psimpl;elimstore;psimpl;rewrite ?MEM;split.
   + right;right;right;left;split;[exact NZ|];exists n,r,sep;exact (conj SHAPE (conj SEP (conj ROOT (conj eq_refl eq_refl)))).
   + split;[exact SAVED|];unfold dirname_regs;repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;assert (POS:0<cursor) by (clear - BC;lia).
   unfold dirname_run_scanning;split;[exact NZ|];exists n,r,sep,(cursor-1);split;[exact SHAPE|];split;[exact SEP|];split.
   + apply directory_run_advance;assumption.
   + unfold dirname_regs;psimpl;elimstore;psimpl;repeat split;try first[reflexivity|assumption].
     rewrite (msub_sub 32 cursor 1 ltac:(clear - POS;lia));rewrite N.mod_small by (clear - CUR FIT RANGE BOUND;lia);reflexivity.
Qed.

Lemma dirname_store_address:forall m p c,
 setmem 32 LittleE 1 m (1+p+c) 0=setmem 32 LittleE 1 m (p+(c+1)) 0.
Proof. intros;f_equal;clear;lia. Qed.
Lemma dirname_cut_segment:forall s0 s,path_pre s0 ->dirname_cut_ready s0 s ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46875,s)::t).
Proof.
 intros s0 s PRE [[NZ (n & r & sep & cursor & SHAPE & SEP & RUN & MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX & AX)] BC] t.
 rewrite AX in BC;pose proof (directory_run_prefix _ _ _ _ _ SEP RUN BC) as [D CUT].
 assert (RESULT:dirname_result s0 (cdecl_arg s0) (dirname_cut s0 (cursor+1))).
 { right;right;right;right;split;[exact NZ|];exists n,r,sep,(cursor+1);split;[exact SHAPE|];split;[exact SEP|];split;[exact D|];split.
   - replace (cursor+1-1) with cursor by (clear;lia);exact BC.
   - exact (conj CUT (conj eq_refl eq_refl)). }
 assert (EQ:setmem 32 LittleE 1 (dirname_seed s0) (1+cdecl_arg s0+cursor) 0=dirname_cut s0 (cursor+1)) by (unfold dirname_cut;apply dirname_store_address).
 eapply (dirname_cut_machine_segment s0 s (cdecl_arg s0) cursor (dirname_seed s0));[exact MEM| |exact DX|exact AX|rewrite EQ;exact RESULT|rewrite EQ;apply (dirname_result_saved s0 (cdecl_arg s0) _ PRE RESULT)].
 unfold dirname_regs;repeat split;assumption.
Qed.
Lemma dirname_restore_segment:forall s0 s,path_pre s0 ->dirname_restore s0 s ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46822,s)::t).
Proof.
 intros s0 s PRE (ret & RESULT & SAVED & (SP & BX & SI & DI & BP & RD & WR & DF) & AX) t.
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND;repeat x86_step.
 unfold dirname_post;exists ret;unfold cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;rewrite SAVED,(N.mod_small _ _ BOUND).
 repeat split;first[exact RESULT|reflexivity|assumption].
Qed.
