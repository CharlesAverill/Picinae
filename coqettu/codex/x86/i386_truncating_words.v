(* Exact word-loop endpoint/remaining history and protected saved words. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_strings i386_binary_call i386_byte_copy i386_bounded_copy i386_memory_copy i386_call_pair.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_memory.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma truncating_bytes_store_stack:forall s0 k m depth value,truncating_copy_pre s0 ->k<=memory_copy_count s0 ->depth<=64 ->
 setmem 32 LittleE 4 (copy_bytes (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k m) (msub 32 (s0 R_ESP) depth) value=
 copy_bytes (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth) value).
Proof.
 intros s0 k m depth value PRE K D;apply copy_bytes_store_commute;eapply noverlap_shrink;[|exact (truncating_copy_stack_protected s0 depth PRE D)];rewrite msub_diag;exact K.
Qed.
Lemma truncating_word_setup_memory:forall s0 k,truncating_copy_pre s0 ->k<=memory_copy_count s0 ->
 setmem 32 LittleE 4
 (setmem 32 LittleE 4 (truncating_copy_memory s0 None k false) (msub 32 (s0 R_ESP) 36) (binary_arg2 s0+(memory_copy_count s0-1)))
 (msub 32 (s0 R_ESP) 32) (memory_copy_count s0-1-k)=truncating_copy_memory s0 (Some k) k false.
Proof.
 intros s0 k PRE K;unfold truncating_copy_memory,copy_maybe_zero;rewrite !truncating_bytes_store_stack by (first[exact PRE|exact K|clear;lia]);unfold truncating_copy_seed;rewrite setmem_mod_r;reflexivity.
Qed.
Lemma truncating_word_save_remaining:forall s0 h k,truncating_copy_pre s0 ->k<=memory_copy_count s0 ->
 setmem 32 LittleE 4 (truncating_copy_memory s0 (Some h) k false) (msub 32 (s0 R_ESP) 32) (memory_copy_count s0-1-k)=truncating_copy_memory s0 (Some k) k false.
Proof.
 intros s0 h k PRE K;unfold truncating_copy_memory,copy_maybe_zero;rewrite truncating_bytes_store_stack by (first[exact PRE|exact K|clear;lia]);unfold truncating_copy_seed;rewrite call_setmem_shadow;reflexivity.
Qed.
Lemma truncating_memory_stack_word:forall s0 h k (z:bool) depth,truncating_copy_pre s0 ->k+(if z then 1 else 0)<=memory_copy_count s0 ->depth<=64 ->
 getmem 32 LittleE 4 (truncating_copy_memory s0 h k z) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (truncating_copy_seed s0 h) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 h k z depth PRE K D;unfold truncating_copy_memory;apply copy_maybe_zero_frame;eapply noverlap_shrink;[|exact (truncating_copy_stack_protected s0 depth PRE D)];rewrite msub_diag;exact K.
Qed.
Lemma truncating_seed_saved:forall s0 h depth,depth=4 \/depth=8 \/depth=12 \/depth=16 ->
 getmem 32 LittleE 4 (truncating_copy_seed s0 h) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (save4_registers s0) (msub 32 (s0 R_ESP) depth).
Proof. intros s0 h depth D;unfold truncating_copy_seed;destruct h;rewrite ?deep_saved_word_frame by (clear - D;lia);reflexivity. Qed.
Lemma truncating_word_endpoint:forall s0 h k,truncating_copy_pre s0 ->k<=memory_copy_count s0 ->
 getmem 32 LittleE 4 (truncating_copy_memory s0 (Some h) k false) (msub 32 (s0 R_ESP) 36)=(binary_arg2 s0+(memory_copy_count s0-1)) mod 2^32.
Proof.
 intros s0 h k PRE K;rewrite truncating_memory_stack_word by (first[exact PRE|cbn;try rewrite N.add_0_r;exact K|clear;lia]);unfold truncating_copy_seed.
 rewrite deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);rewrite N.Div0.mod_mod;reflexivity.
Qed.
Lemma truncating_word_remaining:forall s0 h k,truncating_copy_pre s0 ->k<=memory_copy_count s0 ->
 getmem 32 LittleE 4 (truncating_copy_memory s0 (Some h) k false) (msub 32 (s0 R_ESP) 32)=memory_copy_count s0-1-h.
Proof.
 intros s0 h k PRE K;rewrite truncating_memory_stack_word by (first[exact PRE|cbn;try rewrite N.add_0_r;exact K|clear;lia]);unfold truncating_copy_seed;rewrite getmem_setmem by (clear;lia).
 apply N.mod_small;pose proof (memory_copy_count_bound s0);clear - H;lia.
Qed.
Lemma truncating_endmem_stack_word:forall s0 h k depth,truncating_copy_pre s0 ->
 k+(if negb (memory_copy_count s0=?0) then 1 else 0)<=memory_copy_count s0 ->depth<=64 ->
 getmem 32 LittleE 4 (truncating_copy_endmem s0 h k) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (truncating_copy_call_seed s0 h k) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 h k depth PRE K D;unfold truncating_copy_endmem;apply copy_maybe_zero_frame;eapply noverlap_shrink;[|exact (truncating_copy_stack_protected s0 depth PRE D)];rewrite msub_diag;exact K.
Qed.
Lemma truncating_call_seed_saved:forall s0 h k depth,depth=4 \/depth=8 \/depth=12 \/depth=16 ->
 getmem 32 LittleE 4 (truncating_copy_call_seed s0 h k) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (save4_registers s0) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 h k depth D;unfold truncating_copy_call_seed;rewrite !deep_saved_word_frame by (clear - D;lia);apply truncating_seed_saved;exact D.
Qed.
Lemma truncating_call_argument:forall s0 h k,truncating_copy_pre s0 ->
 k+(if negb (memory_copy_count s0=?0) then 1 else 0)<=memory_copy_count s0 ->
 getmem 32 LittleE 4 (truncating_copy_endmem s0 h k) (msub 32 (s0 R_ESP) 60)=(binary_arg2 s0+k) mod 2^32.
Proof.
 intros s0 h k PRE K;rewrite truncating_endmem_stack_word by (first[exact PRE|exact K|clear;lia]);unfold truncating_copy_call_seed.
 rewrite deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);rewrite N.Div0.mod_mod;reflexivity.
Qed.
Lemma truncating_call_ra:forall s0 h k,truncating_copy_pre s0 ->
 k+(if negb (memory_copy_count s0=?0) then 1 else 0)<=memory_copy_count s0 ->
 getmem 32 LittleE 4 (truncating_copy_endmem s0 h k) (msub 32 (s0 R_ESP) 64)=0x31592.
Proof.
 intros s0 h k PRE K;rewrite truncating_endmem_stack_word by (first[exact PRE|exact K|clear;lia]);unfold truncating_copy_call_seed;rewrite getmem_setmem by (clear;lia);reflexivity.
Qed.
