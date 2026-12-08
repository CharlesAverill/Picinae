Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_byte_copy.
From Picinae.coqettu.codex.x86 Require Import i386_memory_copy i386_memory_copy_arith memcpy_i386 memcpy_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma memcpy_entry_segment:forall s0 (PRE0:memory_copy_pre s0) t1,
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75dad,s0)::t1).
Proof.
 intros s0 PRE0 t1;pose proof (proj1 (proj2 PRE0)) as DF.
 do 2 x86_step;unfold memcpy_saved,save_si_di_memory;psimpl;repeat split;first[assumption|reflexivity].
Qed.
Lemma memcpy_setup_segment:forall s0 s t1,memcpy_saved s0 s ->
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75daf,s)::t1).
Proof.
 intros s0 s t1 (MEM & SP & BX & BP & RD & WR & DF).
 assert (PB:cdecl_arg s0<2^32) by (unfold cdecl_arg;apply getmem_bound).
 assert (QB:binary_arg2 s0<2^32) by (unfold binary_arg2;apply getmem_bound).
 do 4 x86_step;unfold memcpy_setup,memcpy_cursors,memory_copy_frame,memory_copy_memory;psimpl.
 rewrite !save_si_di_stack_word by (clear;lia).
 fold (cdecl_arg s0) (binary_arg2 s0) (memory_copy_count s0).
 rewrite ?N.add_0_r,?(N.mod_small _ _ PB),?(N.mod_small _ _ QB).
 repeat split;first[assumption|reflexivity].
Qed.
Lemma memcpy_restore_segment:forall s0 s (PRE0:memory_copy_pre s0) t1,memory_copy_frame s0 (memory_copy_count s0) s ->
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75de4,s)::t1).
Proof.
 intros s0 s PRE0 t1 (MEM & SP & BX & BP & AX & RD & WR & DF).
 pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
 pose proof (proj1 PRE0 R_ESI 32 eq_refl) as SIB.
 pose proof (proj1 PRE0 R_EDI 32 eq_refl) as DIB.
 pose proof (memory_copy_saved_slot s0 (memory_copy_count s0) 8 PRE0 ltac:(clear;lia) ltac:(clear;lia)) as DI.
 pose proof (memory_copy_saved_slot s0 (memory_copy_count s0) 4 PRE0 ltac:(clear;lia) ltac:(clear;lia)) as SI.
 rewrite (save_si_di_load_di s0 DIB) in DI;rewrite (save_si_di_load_si s0 SIB) in SI.
 do 2 x86_step;unfold memcpy_post,cdecl_leaf_post,cdecl_leaf_frame,memory_copy_reference;psimpl.
 rewrite DI,SI;try rewrite (N.mod_small (s0 R_ESP) (2^32) SPB).
 repeat split;first[assumption|reflexivity].
Qed.
