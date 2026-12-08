(* Shared original linear inputs with lfind's shallower caller stack window. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_memory i386_byte_fill i386_deep_stack.
From Picinae.coqettu.codex.x86 Require Import lsearch_memory.
From Stdlib Require Import NArith Lia.
Open Scope N.
Definition lfind_window s0:=msub 32 (s0 R_ESP) 48.
Definition lfind_memory_frame s0 m:=memory_region_frame (s0 V_MEM32) m (lfind_window s0) 72.
Lemma lfind_stack_store_frame:forall s0 m d value,4<=d ->d<=48 ->lfind_memory_frame s0 m ->
 lfind_memory_frame s0(setmem 32 LittleE 4 m(msub 32(s0 R_ESP)d)value).
Proof.
 intros s0 m d value LO HI FRAME;unfold lfind_memory_frame in *.
 assert(ADDR:msub 32(s0 R_ESP)d=(lfind_window s0+(48-d))mod 2^32).
 { unfold lfind_window;replace 48 with(d+(48-d))at 1 by(clear - HI;lia);rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt;reflexivity. }
 rewrite ADDR,setmem_mod_l;apply byte_fill_frame_store;[clear - LO HI;lia|exact FRAME].
Qed.
