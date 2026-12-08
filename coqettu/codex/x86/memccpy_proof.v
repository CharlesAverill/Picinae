(* memccpy -- musl i386, first-match conditional memory copying

 SPECIFICATION
 void *memccpy(void *restrict dest,const void *restrict src,int c,size_t n);
 Copy at most n bytes from src to dest, stopping after the first unsigned-byte
 match of c; return the following destination pointer, or NULL after n misses.
 Source: local memccpy(3), Linux man-pages6.9.1,2024-05-02 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x20e00/global0x30e00,RET0x30ee0,image base0x10000,72 reachable instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original dest/src/int/count at ESP+4/+8/+12/+16. All character representations,
 count words and alignments; no direction-flag premise. Dest n bytes avoid the
 32-byte save/return region at ESP-28, src n bytes avoid the28-byte write frame,
 and the full input/output regions are nonoverlapping. Count0 permits NULL.
 Execution derives the first matching index or exhaustion, with no caller stop
 witness. The result uses frozen original source memory. Exact memory records
 four saved registers, optional word-loop locals/history, and just the copied
 prefix. Full ABI, original return address, permissions and DF are preserved.
 Modular addresses are supported; a wrapped following pointer may itself be0.
 Partial correctness in any containing program; no termination/access claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_conditional_copy memccpy_i386 memccpy_support
 memccpy_paths_frame memccpy_paths_bytes memccpy_paths_setup memccpy_paths_words memccpy_paths_prefix.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem memccpy_correct_local:forall s0 (PRE0:conditional_copy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x30e00,s0)),satisfies_all memccpy_i386 (memccpy_invs s0) memccpy_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE PRE0;destruct_inv 32 PRE.
   all: try solve [subst s;apply memccpy_entry_segment;exact PRE0].
   all: eauto using memccpy_prefix_segment,memccpy_word_setup_segment,memccpy_word_head_segment,
    memccpy_word_read_segment,memccpy_word_store_segment,memccpy_tail_segment,memccpy_hit_segment,
    memccpy_absent_segment,memccpy_restore_segment.
Qed.
Theorem memccpy_correct:forall prog (EXT:prog_subset memccpy_i386 prog) s0 (PRE0:conditional_copy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x30e00,s0)),satisfies_all prog (memccpy_invs s0) memccpy_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold memccpy_invs,memccpy_i386 in *;destruct a as [|a];[reflexivity|].
   repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply memccpy_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Lemma conditional_copy_ret_df:forall p ret s x s',p s ret=Some (1,i386_ret) ->can_step p ((x,s'),(Addr ret,s)) ->s' R_DF=s R_DF.
Proof.
 intros p ret s x s' LOOK STEP;inversion STEP;subst.
 rewrite LOOK in LU;injection LU as SZ CODE;subst sz q.
 unfold i386_ret in XS;ISA_step_and_simplify XS;destruct XS as [STORE JUMP];rewrite STORE;psimpl;reflexivity.
Qed.
Theorem memccpy_returns:forall prog (EXT:prog_subset memccpy_i386 prog) s0 (PRE0:conditional_copy_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x30ee0,s)=(Addr 0x30e00,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x30ee0,s)::t)) (UT:unterminated memccpy_exit t),
 exists h k result,k<=conditional_copy_count s0 /\conditional_copy_history k h /\conditional_copy_stop s0 k result /\
 cdecl_returned (conditional_copy_reference s0 h k) result x s' /\conditional_copy_contents s0 k (s' V_MEM32) /\
 s' R_DF=s0 R_DF /\x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (memccpy_correct prog EXT s0 PRE0 t (Addr 0x30ee0,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (memccpy_post s0 s) in INV;destruct INV as (h & k & K & H & FRAME & DF & STOP).
 assert (LOOK:prog s 0x30ee0=Some (1,i386_ret)) by (apply EXT;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x30ee0 _ (s R_EAX) s x s' LOOK (conj eq_refl FRAME) STEP) as RETURN.
 exists h,k,(s R_EAX);split;[exact K|]. split;[exact H|]. split;[exact STOP|]. split;[exact RETURN|].
 split.
 - pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MM;unfold conditional_copy_reference in MM;simpl_stores in MM.
   rewrite MM;apply conditional_copy_contents_result;exact K.
 - split;[rewrite (conditional_copy_ret_df prog 0x30ee0 s x s' LOOK STEP);exact DF|].
   pose proof (proj1 RETURN) as PC;unfold conditional_copy_reference in PC;simpl_stores in PC.
   rewrite (conditional_copy_return_address s0 h k PRE0 K) in PC;exact PC.
Qed.
Lemma memccpy_unsigned_char:forall s0,conditional_copy_char s0=getmem 32 LittleE 4 (s0 V_MEM32) (12+s0 R_ESP) mod 256.
Proof. intro s0;unfold conditional_copy_char;change 256 with (2^(1*8));rewrite getmem_mod;reflexivity. Qed.
