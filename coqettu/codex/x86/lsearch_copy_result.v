(* Exact memcpy result memory retains the caller ABI words and count cell. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory_copy i386_byte_copy i386_memory i386_binary_call i386_deep_stack.
From Picinae.coqettu.codex.x86 Require Import lsearch_memory lsearch_world lsearch_support lsearch_insert_memory lsearch_copy_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_above_inside:forall s0 off,off<=20 ->msub 32 (off+s0 R_ESP) (lsearch_window s0)+4<=96.
Proof.
 intros s0 off OFF;unfold lsearch_window;rewrite msub_msub_distr,(N.add_comm off (s0 R_ESP)),add_msub_l.
 rewrite !N.mod_small by (clear - OFF;lia);clear - OFF;lia.
Qed.
Lemma lsearch_final_transport:forall s0 old new,lsearch_final_memory s0 old ->
 (forall p,msub 32 p (lsearch_window s0)+4<=96 ->getmem 32 LittleE 4 new p=getmem 32 LittleE 4 old p) ->lsearch_final_memory s0 new.
Proof.
 intros s0 old new [SAVED ARGS] READ;split.
 - unfold lsearch_saved in *;rewrite !READ by (apply lsearch_child_stack_region;clear;lia);exact SAVED.
 - unfold lsearch_arguments in *;pose proof(READ (0+s0 R_ESP) (lsearch_above_inside s0 0 ltac:(clear;lia))) as RA.
   rewrite N.add_0_l in RA;rewrite RA;rewrite !READ by (apply lsearch_above_inside;clear;lia);exact ARGS.
Qed.
Lemma lsearch_memcpy_saved_final:forall s0 seed sc,lsearch_pre s0 ->lsearch_world s0 seed ->lsearch_copy_frame s0 seed 64 sc ->
 lsearch_final_memory s0 (save_si_di_memory sc).
Proof.
 intros s0 seed sc PRE WORLD (MEM & SP & BP & DI & BX & RD & WR & DF).
 unfold save_si_di_memory;rewrite MEM,SP;psimpl.
 do 2(apply lsearch_stack_final;[clear;lia|clear;lia|]);exact(lsearch_copy_memory_final s0 seed PRE WORLD).
Qed.
Lemma lsearch_memcpy_final:forall s0 seed sc,lsearch_pre s0 ->lsearch_insert_pre s0 ->lsearch_world s0 seed ->lsearch_copy_frame s0 seed 64 sc ->
 lsearch_final_memory s0 (memory_copy_memory sc (linear_width s0)).
Proof.
 intros s0 seed sc PRE INSERT WORLD F.
 pose proof(lsearch_copy_arguments s0 seed sc F) as [DA [SA COUNT]].
 eapply lsearch_final_transport;[exact(lsearch_memcpy_saved_final s0 seed sc PRE WORLD F)|].
 intros p IN;unfold memory_copy_memory;rewrite DA;apply copy_bytes_frame;apply noverlap_symmetry.
 eapply noverlap_shrink with(a1:=lsearch_window s0)(len1:=96);[exact IN|exact(proj1(proj2 INSERT))].
Qed.
Lemma lsearch_copy_memory_count:forall s0 seed,lsearch_pre s0 ->
 getmem 32 LittleE 4 (lsearch_copy_memory s0 seed) (linear_count_pointer s0)=(linear_count s0+1) mod 2^32.
Proof.
 intros s0 seed PRE;unfold lsearch_copy_memory,lsearch_copy_arg3,lsearch_copy_arg2,lsearch_copy_arg1.
 rewrite !lsearch_stack_read by (first[exact(proj1(proj2 PRE))|clear;lia]);apply linear_increment_word.
Qed.
Lemma lsearch_memcpy_count:forall s0 seed sc,lsearch_pre s0 ->lsearch_insert_pre s0 ->lsearch_copy_frame s0 seed 64 sc ->
 getmem 32 LittleE 4 (memory_copy_memory sc (linear_width s0)) (linear_count_pointer s0)=(linear_count s0+1) mod 2^32.
Proof.
 intros s0 seed sc PRE INSERT F;pose proof(lsearch_copy_arguments s0 seed sc F) as [DA [SA COUNT]].
 unfold memory_copy_memory;rewrite DA;rewrite copy_bytes_frame.
 - unfold save_si_di_memory;rewrite (proj1 F),(proj1(proj2 F));psimpl.
   rewrite !lsearch_stack_read by (first[exact(proj1(proj2 PRE))|clear;lia]);rewrite (N.add_comm 1 (linear_count s0));apply lsearch_copy_memory_count;exact PRE.
 - exact(proj2(proj2(proj2(proj2 INSERT)))).
Qed.
