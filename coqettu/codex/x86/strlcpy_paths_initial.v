Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_byte_copy i386_stack4 i386_deep_stack i386_strings i386_binary_call i386_memory_copy i386_bounded_copy.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_memory strlcpy_i386 strlcpy_linked strlcpy_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strlcpy_entry_segment:forall s0 t1,
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x314c0,s0)::t1).
Proof.
 intros s0 t1;repeat x86_step;unfold strlcpy_saved,strlcpy_frame,truncating_copy_memory,copy_maybe_zero,truncating_copy_seed,save4_registers;psimpl.
 repeat split;reflexivity.
Qed.
Lemma strlcpy_initial_setup_segment:forall s0 s t1,strlcpy_saved s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x314c7,s)::t1).
Proof.
 intros s0 s t1 (MEM & SP & DI & RD & WR & DF).
 assert (SOURCE:getmem 32 LittleE 4 (save4_registers s0) (8+s0 R_ESP)=binary_arg2 s0).
 { unfold save4_registers;rewrite (N.add_comm 8),!deep_stack_word_frame by (clear;lia);unfold binary_arg2;f_equal;clear;lia. }
 assert (COUNT:getmem 32 LittleE 4 (save4_registers s0) (12+s0 R_ESP)=memory_copy_count s0).
 { unfold save4_registers;rewrite (N.add_comm 12),!deep_stack_word_frame by (clear;lia);unfold memory_copy_count;f_equal;clear;lia. }
 unfold truncating_copy_memory,copy_maybe_zero,truncating_copy_seed in MEM;cbn [copy_bytes] in MEM.
 repeat x86_step;unfold strlcpy_initial,strlcpy_saved,strlcpy_frame,truncating_copy_memory,copy_maybe_zero,truncating_copy_seed;psimpl.
 try rewrite SOURCE;try rewrite COUNT;fold (binary_arg2 s0) (memory_copy_count s0);repeat split;first[assumption|reflexivity].
Qed.
