(* Returned active basename is a nonempty NUL-terminated original component. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_pathname i386_path_stack basename_memory.
From Stdlib Require Import NArith Lia.
Open Scope N.
Lemma basename_component_first_nul:forall s0 m n r b,path_pre s0 ->cdecl_arg s0<>0 ->basename_trim s0 m n r ->b<r ->
 first_nul m ((cdecl_arg s0+b) mod 2^32) (r-b) /\0<r-b.
Proof.
 intros s0 m n r b PRE NZ TRIM B;pose proof TRIM as (FIRST & RANGE & SUFFIX & MEMORY).
 split;[|clear - B;lia];split;[pose proof (proj1 FIRST) as BOUND;clear - BOUND RANGE;lia|];split.
 - intros i I;rewrite byte_add_mod.
   rewrite (basename_trim_read s0 m n r (b+i) PRE NZ TRIM ltac:(clear - I B;lia)).
   apply (proj1 (proj2 FIRST));clear - I B RANGE;lia.
 - rewrite byte_add_mod;replace (b+(r-b)) with r by (clear - B;lia).
   apply (path_trimmed_terminator (basename_seed s0) m (cdecl_arg s0) n r (proj1 FIRST) (proj2 RANGE)).
   + rewrite (path_input_reads s0 (basename_seed s0) PRE NZ (path_m4_frame s0 _ _) n (proj1 (proj2 FIRST))).
     exact (proj2 (proj2 FIRST)).
   + exact MEMORY.
Qed.
