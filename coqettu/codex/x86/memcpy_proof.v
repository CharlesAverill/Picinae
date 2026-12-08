(* memcpy -- musl i386, exact original-memory copying

 SPECIFICATION
 void *memcpy(void *restrict dest,const void *restrict src,size_t n);
 Copy n bytes between nonoverlapping buffers and return dest. Source: local
 Linux man-pages6.9.1, memcpy(3),2024-05-02, paraphrased. The machine contract
 also covers zero-count NULL buffers, which this binary does not dereference.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x65dad/global0x75dad, RET0x75de6, image base0x10000.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original dest/src/count at ESP+4/+8/+12, declared register widths and ABI DF0.
 Dest's n bytes avoid the12-byte saved-register/return region at entryESP-8;
 src's n bytes avoid the8 saved bytes and dest's n bytes. No artificial count
 bound, alignment, loop count or caller stopping witness. Prove the byte-prefix,
 REP word and byte-tail loops for every count word/alignment, with all reads
 from frozen original src memory. Exact final memory includes the ESI/EDI saves
 and n copied bytes. EAXdest, callee-saved registers, permissions, original return
 address, stack pop and DF0 are proved in arbitrary containing programs.
 Partial correctness; no termination or concrete memory-access success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_zero_call.
From Picinae.coqettu.codex.x86 Require Import i386_memory_copy i386_memory_copy_arith memcpy_i386 memcpy_support
 memcpy_paths_frame memcpy_paths_words memcpy_paths_tail memcpy_paths_prefix.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem memcpy_correct_local:forall s0 (PRE0:memory_copy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x75dad,s0)),satisfies_all memcpy_i386 (memcpy_invs s0) memcpy_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE PRE0;destruct_inv 32 PRE.
   all: try solve [subst s;apply memcpy_entry_segment;exact PRE0].
   all: eauto using memcpy_setup_segment,memcpy_branch_segment,memcpy_prefix_segment,memcpy_word_setup_segment,
    memcpy_rep_segment,memcpy_tail_setup_segment,memcpy_tail_segment,memcpy_restore_segment.
Qed.
Theorem memcpy_correct:forall prog (EXT:prog_subset memcpy_i386 prog) s0 (PRE0:memory_copy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x75dad,s0)),satisfies_all prog (memcpy_invs s0) memcpy_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold memcpy_invs,memcpy_i386 in *;destruct a as [|a];[reflexivity|].
   repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply memcpy_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem memcpy_returns:forall prog (EXT:prog_subset memcpy_i386 prog) s0 (PRE0:memory_copy_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x75de6,s)=(Addr 0x75dad,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x75de6,s)::t)) (UT:unterminated memcpy_exit t),
 cdecl_returned (memory_copy_reference s0) (cdecl_arg s0) x s' /\
 memory_copy_contents s0 (s' V_MEM32) /\s' R_DF=0 /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (memcpy_correct prog EXT s0 PRE0 t (Addr 0x75de6,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (memcpy_post s0 s) in INV;destruct INV as [POST DF].
 assert (LOOK:prog s 0x75de6=Some (1,i386_ret)) by (apply EXT;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x75de6 _ _ s x s' LOOK POST STEP) as RETURN.
 split;[exact RETURN|]. split.
 - pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MM;unfold memory_copy_reference in MM;simpl_stores in MM.
   rewrite MM;apply memory_copy_contents_result.
 - split;[exact (zero_ret_step_df prog 0x75de6 s x s' LOOK DF STEP)|].
   pose proof (proj1 RETURN) as PC;unfold memory_copy_reference in PC;simpl_stores in PC.
   rewrite (memory_copy_return_address s0 PRE0) in PC;exact PC.
Qed.
