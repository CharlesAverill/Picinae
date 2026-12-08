(* Frozen original-memory copying with the real ESI/EDI stack saves. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_memory i386_byte_copy i386_byte_copy_word i386_search_arith.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition memory_copy_count s0:=getmem 32 LittleE 4 (s0 V_MEM32) (12+s0 R_ESP).
Definition save_si_di_memory s0:=setmem 32 LittleE 4
 (setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) (s0 R_ESI))
 (msub 32 (s0 R_ESP) 8) (s0 R_EDI).
Definition memory_copy_pre s0:=models x86typctx s0 /\s0 R_DF=0 /\
 ~overlap 32 (msub 32 (s0 R_ESP) 8) 12 (cdecl_arg s0) (memory_copy_count s0) /\
 ~overlap 32 (msub 32 (s0 R_ESP) 8) 8 (binary_arg2 s0) (memory_copy_count s0) /\
 ~overlap 32 (cdecl_arg s0) (memory_copy_count s0) (binary_arg2 s0) (memory_copy_count s0).
Definition memory_copy_memory s0 k:=copy_bytes (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k (save_si_di_memory s0).
Definition memory_copy_reference s0:=s0[V_MEM32:=memory_copy_memory s0 (memory_copy_count s0)].
Definition memory_copy_frame s0 k s:=s V_MEM32=memory_copy_memory s0 k /\s R_ESP=msub 32 (s0 R_ESP) 8 /\
 s R_EBX=s0 R_EBX /\s R_EBP=s0 R_EBP /\s R_EAX=cdecl_arg s0 /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Lemma memory_copy_count_bound:forall s0,memory_copy_count s0<2^32.
Proof. intros;apply getmem_bound. Qed.
Lemma save_si_di_stack_word:forall s0 off,off<=12 ->getmem 32 LittleE 4 (save_si_di_memory s0) (off+s0 R_ESP)=
 getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 off OFF;unfold save_si_di_memory;rewrite (N.add_comm off (s0 R_ESP)),!deep_stack_word_frame by (clear - OFF;lia);reflexivity.
Qed.
Lemma save_si_di_load_di:forall s0,s0 R_EDI<2^32 ->getmem 32 LittleE 4 (save_si_di_memory s0) (msub 32 (s0 R_ESP) 8)=s0 R_EDI.
Proof. intros s0 B;unfold save_si_di_memory;rewrite getmem_setmem by (clear;lia);apply N.mod_small;exact B. Qed.
Lemma save_si_di_load_si:forall s0,s0 R_ESI<2^32 ->getmem 32 LittleE 4 (save_si_di_memory s0) (msub 32 (s0 R_ESP) 4)=s0 R_ESI.
Proof.
 intros s0 B;unfold save_si_di_memory;rewrite deep_saved_word_frame by (clear;lia).
 rewrite getmem_setmem by (clear;lia);apply N.mod_small;exact B.
Qed.
Lemma memory_copy_source_read:forall s0 k len,memory_copy_pre s0 ->k+len<=memory_copy_count s0 ->
 getmem 32 LittleE len (memory_copy_memory s0 k) (binary_arg2 s0+k)=getmem 32 LittleE len (s0 V_MEM32) (binary_arg2 s0+k).
Proof.
 intros s0 k len (_ & DF & DEST & STACK & SOURCE) FIT;unfold memory_copy_memory.
 assert (COPYNO:~overlap 32 (cdecl_arg s0) k (binary_arg2 s0+k) len).
 { apply noverlap_symmetry;apply (noverlap_index_l 32 (binary_arg2 s0) (memory_copy_count s0) (cdecl_arg s0) k k len).
   - apply noverlap_symmetry;eapply noverlap_shrink;[|exact SOURCE];rewrite msub_diag;clear - FIT;lia.
   - exact FIT. }
 rewrite (copy_bytes_frame _ _ _ _ _ _ _ COPYNO).
 unfold save_si_di_memory.
 rewrite !descending_stack_read with (total:=8) (n:=memory_copy_count s0) (off:=k) by (first[exact STACK|exact FIT|clear;lia]);reflexivity.
Qed.
Lemma memory_copy_step1:forall s0 k,setmem 32 LittleE 1 (memory_copy_memory s0 k) (cdecl_arg s0+k)
 (getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k))=memory_copy_memory s0 (k+1).
Proof. intros;unfold memory_copy_memory;rewrite copy_bytes_succ;reflexivity. Qed.
Lemma memory_copy_step4:forall s0 k,setmem 32 LittleE 4 (memory_copy_memory s0 k) (cdecl_arg s0+k)
 (getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k))=memory_copy_memory s0 (k+4).
Proof. intros;apply copy_bytes_four. Qed.
Definition memory_copy_contents s0 m:=forall i,i<memory_copy_count s0 ->
 getmem 32 LittleE 1 m (cdecl_arg s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+i).
Lemma memory_copy_contents_result:forall s0,memory_copy_contents s0 (memory_copy_memory s0 (memory_copy_count s0)).
Proof.
 intros s0 i I;apply copy_bytes_prefix;[pose proof (memory_copy_count_bound s0);lia|exact I].
Qed.
Lemma memory_copy_saved_slot:forall s0 k depth,memory_copy_pre s0 ->k<=memory_copy_count s0 ->depth<=8 ->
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
Lemma memory_copy_return_address:forall s0,memory_copy_pre s0 ->
 getmem 32 LittleE 4 (memory_copy_memory s0 (memory_copy_count s0)) (s0 R_ESP)=
 getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
 intros s0 PRE;pose proof (memory_copy_saved_slot s0 (memory_copy_count s0) 0 PRE ltac:(clear;lia) ltac:(clear;lia)) as RA.
 rewrite msub_0_r,!getmem_mod_l in RA.
 pose proof (save_si_di_stack_word s0 0 ltac:(clear;lia)) as OLD;rewrite N.add_0_l in OLD.
 rewrite OLD in RA;exact RA.
Qed.
