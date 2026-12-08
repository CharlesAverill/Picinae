(* Exact existing memcpy implementation under its forward-safe overlap domain. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_memory i386_byte_copy i386_memory_copy.
From Picinae.coqettu.codex.x86 Require Import i386_copy_overlap.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition forward_copy_pre s0:=models x86typctx s0 /\s0 R_DF=0 /\
 ~overlap 32(msub 32(s0 R_ESP)8)12(cdecl_arg s0)(memory_copy_count s0) /\
 ~overlap 32(msub 32(s0 R_ESP)8)8(binary_arg2 s0)(memory_copy_count s0) /\
 memory_copy_count s0<=msub 32(cdecl_arg s0)(binary_arg2 s0).
Lemma forward_copy_source_read:forall s0 k len,forward_copy_pre s0 ->k+len<=memory_copy_count s0 ->
 getmem 32 LittleE len(memory_copy_memory s0 k)(binary_arg2 s0+k)=getmem 32 LittleE len(s0 V_MEM32)(binary_arg2 s0+k).
Proof.
 intros s0 k len(_ & DF & DEST & STACK & SAFE)FIT;unfold memory_copy_memory.
 pose proof(copy_forward_prefix_separated (cdecl_arg s0)(binary_arg2 s0)(memory_copy_count s0)k len(memory_copy_count_bound s0)SAFE FIT)as NO.
 rewrite(copy_bytes_frame _ _ _ _ _ _ _ NO);unfold save_si_di_memory.
 rewrite !descending_stack_read with(total:=8)(n:=memory_copy_count s0)(off:=k)by(first[exact STACK|exact FIT|clear;lia]);reflexivity.
Qed.
Lemma forward_copy_saved_slot:forall s0 k depth,forward_copy_pre s0 ->k<=memory_copy_count s0 ->depth<=8 ->
 getmem 32 LittleE 4 (memory_copy_memory s0 k) (msub 32 (s0 R_ESP) depth)=
 getmem 32 LittleE 4 (save_si_di_memory s0) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 k depth (_ & DF & DEST & _) K DEP;unfold memory_copy_memory;apply copy_bytes_frame.
 apply noverlap_symmetry.
 assert (NO:~overlap 32 (msub 32 (s0 R_ESP) 8) 12 (cdecl_arg s0) k).
 { apply noverlap_symmetry;apply (noverlap_shrink 32 (cdecl_arg s0) (memory_copy_count s0)
   (msub 32 (s0 R_ESP) 8) 12 (cdecl_arg s0) k);[rewrite msub_diag;clear - K;lia|apply noverlap_symmetry;exact DEST]. }
 apply (noverlap_shrink 32 (msub 32 (s0 R_ESP) 8) 12 (cdecl_arg s0) k (msub 32 (s0 R_ESP) depth) 4).
 - rewrite stack_depth_difference,msub_sub by (clear - DEP;lia).
   rewrite N.mod_small by (clear - DEP;lia);clear - DEP;lia.
 - exact NO.
Qed.
Lemma forward_copy_return_address:forall s0,forward_copy_pre s0 ->
 getmem 32 LittleE 4 (memory_copy_memory s0 (memory_copy_count s0)) (s0 R_ESP)=
 getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
 intros s0 PRE;pose proof (forward_copy_saved_slot s0 (memory_copy_count s0) 0 PRE ltac:(clear;lia) ltac:(clear;lia)) as RA.
 rewrite msub_0_r,!getmem_mod_l in RA.
 pose proof (save_si_di_stack_word s0 0 ltac:(clear;lia)) as OLD;rewrite N.add_0_l in OLD.
 rewrite OLD in RA;exact RA.
Qed.
