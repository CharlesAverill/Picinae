(* Original-source transport through the real final PIC/strlen stack writes. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_strings i386_binary_call i386_bounded_copy i386_memory_copy.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_copy i386_truncating_memory.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma truncating_call_source_word:forall s0 h k j,truncating_copy_pre s0 ->
 k+(if negb (memory_copy_count s0=?0) then 1 else 0)<=memory_copy_count s0 ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) j ->
 getmem 32 LittleE 4 (truncating_copy_endmem s0 h k) (binary_arg2 s0+j)=getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+j).
Proof.
 intros s0 h k j (_ & DEST & SAFE) K PREFIX;destruct (SAFE j PREFIX) as [STACK SOURCE].
 unfold truncating_copy_endmem;rewrite copy_maybe_zero_frame.
 - unfold truncating_copy_call_seed,truncating_copy_seed,save4_registers;destruct h;
   replace (binary_arg2 s0+j) with ((binary_arg2 s0+j)+0) by (clear;lia);
   rewrite !descending_stack_read with (total:=64) (n:=4) by (first[exact STACK|clear;lia]);reflexivity.
 - eapply noverlap_shrink;[|exact SOURCE];rewrite msub_diag;exact K.
Qed.
Lemma truncating_call_source_byte:forall s0 h k j,truncating_copy_pre s0 ->
 k+(if negb (memory_copy_count s0=?0) then 1 else 0)<=memory_copy_count s0 ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) j ->
 getmem 32 LittleE 1 (truncating_copy_endmem s0 h k) (binary_arg2 s0+j)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+j).
Proof.
 intros s0 h k j PRE K PREFIX;pose proof (truncating_call_source_word s0 h k j PRE K PREFIX) as WORD.
 apply (f_equal (fun x=>x mod 2^(1*8))) in WORD;rewrite !getmem_mod in WORD;exact WORD.
Qed.
Lemma truncating_call_prefix_back:forall s0 h k r,truncating_copy_pre s0 ->
 k+(if negb (memory_copy_count s0=?0) then 1 else 0)<=memory_copy_count s0 ->
 nonzero_prefix (truncating_copy_endmem s0 h k) (binary_arg2 s0) r ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r.
Proof.
 intros s0 h k r PRE K PREFIX;unfold nonzero_prefix in *;eapply conditional_prefix_transfer;[|exact PREFIX].
 intros j J;apply truncating_call_source_byte;assumption.
Qed.
Lemma truncating_call_first_nul:forall s0 h k rest,truncating_copy_pre s0 ->
 k+(if negb (memory_copy_count s0=?0) then 1 else 0)<=memory_copy_count s0 ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 first_nul (truncating_copy_endmem s0 h k) ((binary_arg2 s0+k) mod 2^32) rest ->
 first_nul (s0 V_MEM32) (binary_arg2 s0) (k+rest).
Proof.
 intros s0 h k rest PRE K PREFIX (R & SUFFIX & ZERO).
 assert (COPIED:nonzero_prefix (truncating_copy_endmem s0 h k) (binary_arg2 s0) k).
 { intros i I;rewrite truncating_call_source_byte;[apply PREFIX;exact I|exact PRE|exact K|].
   intros j J;apply PREFIX;clear - J I;lia. }
 pose proof (nonzero_prefix_append _ _ _ _ COPIED SUFFIX) as CURRENT.
 pose proof (truncating_call_prefix_back s0 h k (k+rest) PRE K CURRENT) as ORIGINAL.
 rewrite byte_add_mod in ZERO;rewrite (truncating_call_source_byte s0 h k (k+rest) PRE K ORIGINAL) in ZERO.
 apply (first_nul_suffix_join (s0 V_MEM32) (binary_arg2 s0) k rest PREFIX);split;[exact R|]. split.
 - intros i I;rewrite byte_add_mod;apply ORIGINAL;clear - I;lia.
 - rewrite byte_add_mod;exact ZERO.
Qed.
Lemma truncating_call_outer_word:forall s0 h k off,truncating_copy_pre s0 ->
 k+(if negb (memory_copy_count s0=?0) then 1 else 0)<=memory_copy_count s0 ->off<=12 ->
 getmem 32 LittleE 4 (truncating_copy_endmem s0 h k) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 h k off (_ & DEST & _) K OFF;unfold truncating_copy_endmem;rewrite copy_maybe_zero_frame.
 - unfold truncating_copy_call_seed;rewrite (N.add_comm off),!deep_stack_word_frame by (clear - OFF;lia).
   rewrite (N.add_comm (s0 R_ESP));apply truncating_copy_seed_outer;exact OFF.
 - apply noverlap_symmetry.
   assert (SLOT:~overlap 32 (off+s0 R_ESP) 4 (cdecl_arg s0) (memory_copy_count s0)).
   { eapply noverlap_shrink;[|exact DEST];replace (off+s0 R_ESP) with (s0 R_ESP+off) by (clear;lia).
     rewrite msub_msub_distr,add_msub_l,mp2_add_l;rewrite N.mod_small by (clear - OFF;lia);clear - OFF;lia. }
   apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;exact SLOT];rewrite msub_diag;exact K.
Qed.
