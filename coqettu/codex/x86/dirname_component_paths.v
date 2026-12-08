(* Backwards final-component search: no separator, or start of separator run. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_strings.
From Picinae.coqettu.codex.x86 Require Import dirname_i386 i386_pathname i386_path_stack i386_directory_span dirname_memory dirname_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma directory_previous_byte:forall m p b,0<b ->getmem 32 LittleE 1 m (msub 32 (p+b) 1)=getmem 32 LittleE 1 m (p+(b-1)).
Proof.
 intros m p b B;rewrite <-add_msub_assoc,getmem_mod_l,(msub_sub 32 b 1 ltac:(clear - B;lia));apply byte_offset_mod.
Qed.
Lemma dirname_component_segment:forall s0 s,path_pre s0 ->dirname_scanning s0 s ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46850,s)::t).
Proof.
 intros s0 s PRE [NZ (n & r & b & SHAPE & LAST & FIT & SCAN & MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX & AX)] t.
 pose proof SHAPE as (FIRST & RANGE & SUFFIX);pose proof (proj1 FIRST) as BOUND.
 pose proof (path_m4_saved s0 0x46806 0x46834 (proj1 PRE)) as SAVED;fold (dirname_seed s0) in SAVED.
 pose proof (dirname_seed_read s0 n (b-1) PRE NZ FIRST ltac:(clear - RANGE FIT;lia)) as BYTE.
 repeat x86_step.
 - apply N.eqb_eq in BC;unfold dirname_restore;exists path_dot;psimpl;elimstore;psimpl;rewrite MEM;split.
   + right;left;split;[exact NZ|];exists n,r;split;[exact SHAPE|];split;[rewrite <-BC;exact SCAN|exact (conj eq_refl eq_refl)].
   + split;[exact SAVED|];unfold dirname_regs;repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;assert (POS:0<b) by (clear - BC;lia).
   assert (SUB:msub 32 b 1=b-1) by (rewrite msub_sub by (clear - POS;lia);apply N.mod_small;clear - FIT RANGE BOUND;lia).
   rewrite ?SUB in *;rewrite (directory_previous_byte _ _ b POS) in BC0;rewrite BYTE in BC0;apply N.eqb_eq in BC0.
   unfold dirname_run_scanning;split;[exact NZ|];exists n,r,(b-1),(b-1);split;[exact SHAPE|];split.
   + apply directory_separator_found;assumption.
   + split;[apply directory_run_initial|];unfold dirname_regs;psimpl;elimstore;psimpl;rewrite ?SUB;repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;assert (POS:0<b) by (clear - BC;lia).
   assert (SUB:msub 32 b 1=b-1) by (rewrite msub_sub by (clear - POS;lia);apply N.mod_small;clear - FIT RANGE BOUND;lia).
   rewrite ?SUB in *;rewrite (directory_previous_byte _ _ b POS) in BC0;rewrite BYTE in BC0;apply N.eqb_neq in BC0.
   unfold dirname_scanning;split;[exact NZ|];exists n,r,(b-1);split;[exact SHAPE|];split;[exact LAST|];split;[clear - FIT;lia|];split.
   + apply directory_component_advance;assumption.
   + unfold dirname_regs;psimpl;elimstore;psimpl;rewrite ?SUB;repeat split;first[reflexivity|assumption].
Qed.
