(* Every dirname result retains the original saved register and return word. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_strings i386_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_pathname i386_path_stack i386_directory_span dirname_memory.
From Stdlib Require Import NArith Lia.
Open Scope N.
Lemma dirname_result_saved:forall s0 ret m,path_pre s0 ->dirname_result s0 ret m ->
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_EBX.
Proof.
 intros s0 ret m PRE RESULT;destruct RESULT as [INACTIVE|[DOT|[ROOT|[SEPARATOR|CUT]]]].
 - destruct INACTIVE as (INACTIVE & RET & ->);apply path_m2_saved;exact (proj1 PRE).
 - destruct DOT as (NZ & n & r & SHAPE & SCAN & RET & ->);apply path_m4_saved;exact (proj1 PRE).
 - destruct ROOT as (NZ & n & FIRST & POS & SLASH & RET & ->);apply path_m4_saved;exact (proj1 PRE).
 - destruct SEPARATOR as (NZ & n & r & sep & SHAPE & SEP & ROOT & RET & ->);apply path_m4_saved;exact (proj1 PRE).
 - destruct CUT as (NZ & n & r & sep & d & (FIRST & RANGE & SUFFIX) & (FIT & SLASH & SCAN) & D & END & RUN & RET & ->).
   rewrite (dirname_cut_slot s0 n d 4 PRE NZ FIRST ltac:(clear - FIT RANGE D;lia) ltac:(clear;lia));apply path_m4_saved;exact (proj1 PRE).
Qed.
Lemma dirname_result_ra:forall s0 ret m,path_pre s0 ->dirname_result s0 ret m ->
 getmem 32 LittleE 4 m (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
 intros s0 ret m PRE RESULT;destruct RESULT as [INACTIVE|[DOT|[ROOT|[SEPARATOR|CUT]]]].
 - destruct INACTIVE as (INACTIVE & RET & ->).
   pose proof (path_above_read s0 (path_m2 s0 0x46806) 0 (path_m2_frame s0 _) ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;exact RA.
 - destruct DOT as (NZ & n & r & SHAPE & SCAN & RET & ->).
   pose proof (path_above_read s0 (dirname_seed s0) 0 (path_m4_frame s0 _ _) ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;exact RA.
 - destruct ROOT as (NZ & n & FIRST & POS & SLASH & RET & ->).
   pose proof (path_above_read s0 (dirname_seed s0) 0 (path_m4_frame s0 _ _) ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;exact RA.
 - destruct SEPARATOR as (NZ & n & r & sep & SHAPE & SEP & ROOT & RET & ->).
   pose proof (path_above_read s0 (dirname_seed s0) 0 (path_m4_frame s0 _ _) ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;exact RA.
 - destruct CUT as (NZ & n & r & sep & d & (FIRST & RANGE & SUFFIX) & (FIT & SLASH & SCAN) & D & END & RUN & RET & ->).
   pose proof (dirname_cut_above s0 n d 0 PRE NZ FIRST ltac:(clear - FIT RANGE D;lia) ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;exact RA.
Qed.
