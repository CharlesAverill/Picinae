(* Exact PIC/copy call frames and frozen-source transport for mempcpy. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_unary_call i386_byte_copy i386_copy_call i386_memory_copy.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition mempcpy_m2 s0:=unary_m2 s0 0x75efc.
Definition mempcpy_m3 s0:=setmem 32 LittleE 4 (mempcpy_m2 s0) (msub 32 (s0 R_ESP) 20) (memory_copy_count s0).
Definition mempcpy_m4 s0:=setmem 32 LittleE 4 (mempcpy_m3 s0) (msub 32 (s0 R_ESP) 24) (binary_arg2 s0).
Definition mempcpy_m5 s0:=setmem 32 LittleE 4 (mempcpy_m4 s0) (msub 32 (s0 R_ESP) 28) (cdecl_arg s0).
Definition mempcpy_entry s0:=setmem 32 LittleE 4 (mempcpy_m5 s0) (msub 32 (s0 R_ESP) 32) 0x75f16.
Definition mempcpy_seed s0:=setmem 32 LittleE 4
 (setmem 32 LittleE 4 (mempcpy_entry s0) (msub 32 (s0 R_ESP) 36) (s0 R_ESI))
 (msub 32 (s0 R_ESP) 40) (s0 R_EDI).
Definition mempcpy_endmem s0:=copy_bytes (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) (memory_copy_count s0) (mempcpy_seed s0).
Definition mempcpy_reference s0:=s0[V_MEM32:=mempcpy_endmem s0].
Definition mempcpy_pre s0:=models x86typctx s0 /\s0 R_DF=0 /\
 ~overlap 32 (msub 32 (s0 R_ESP) 40) 56 (cdecl_arg s0) (memory_copy_count s0) /\
 ~overlap 32 (msub 32 (s0 R_ESP) 40) 40 (binary_arg2 s0) (memory_copy_count s0) /\
 ~overlap 32 (cdecl_arg s0) (memory_copy_count s0) (binary_arg2 s0) (memory_copy_count s0).
Definition mempcpy_frame s0 m depth s:=unary_frame s0 m depth s /\s R_DF=0.
Lemma mempcpy_m2_outer:forall s0 off,off<=12 ->getmem 32 LittleE 4 (mempcpy_m2 s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 off OFF;unfold mempcpy_m2,unary_m2,unary_m1,save_ebx_memory.
 rewrite (N.add_comm off),!deep_stack_word_frame by (clear - OFF;lia);reflexivity.
Qed.
Lemma mempcpy_callee_args:forall s0 sc,mempcpy_frame s0 (mempcpy_entry s0) 32 sc ->
 cdecl_arg sc=cdecl_arg s0 /\binary_arg2 sc=binary_arg2 s0 /\memory_copy_count sc=memory_copy_count s0.
Proof.
 intros s0 sc [(MEM & SP & SI & DI & BP & RD & WR) DF].
 unfold cdecl_arg at 1;unfold binary_arg2 at 1;unfold memory_copy_count at 1;rewrite MEM,SP;psimpl.
 unfold mempcpy_entry,mempcpy_m5,mempcpy_m4,mempcpy_m3.
 repeat split;rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;
 first[unfold cdecl_arg;apply getmem_bound|unfold binary_arg2;apply getmem_bound|apply memory_copy_count_bound].
Qed.
Lemma mempcpy_entry_read:forall s0 i,mempcpy_pre s0 ->i<memory_copy_count s0 ->
 getmem 32 LittleE 1 (mempcpy_entry s0) (binary_arg2 s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+i).
Proof.
 intros s0 i (_ & DF & DEST & STACK & NO) I.
 unfold mempcpy_entry,mempcpy_m5,mempcpy_m4,mempcpy_m3,mempcpy_m2,unary_m2,unary_m1,save_ebx_memory.
 rewrite !descending_stack_read with (total:=40) (n:=memory_copy_count s0) (off:=i) by (first[exact STACK|clear - I;lia]);reflexivity.
Qed.
Lemma mempcpy_callee_pre:forall s0 sc,mempcpy_pre s0 ->models x86typctx sc ->mempcpy_frame s0 (mempcpy_entry s0) 32 sc ->memory_copy_pre sc.
Proof.
 intros s0 sc PRE MDL F;pose proof (mempcpy_callee_args s0 sc F) as (P & Q & N).
 destruct PRE as (M & DF & DEST & STACK & NO);destruct F as [(MEM & SP & SI & DI & BP & RD & WR) CDF].
 unfold memory_copy_pre;rewrite P,Q,N,SP;psimpl;split;[exact MDL|]. split;[exact CDF|]. split;[|split;[|exact NO]].
 - eapply noverlap_shrink;[|exact DEST];rewrite msub_diag;clear;lia.
 - eapply noverlap_shrink;[|exact STACK];rewrite msub_diag;clear;lia.
Qed.
Lemma mempcpy_callee_endmem:forall s0 sc,mempcpy_pre s0 ->mempcpy_frame s0 (mempcpy_entry s0) 32 sc ->
 memory_copy_memory sc (memory_copy_count sc)=mempcpy_endmem s0.
Proof.
 intros s0 sc PRE F;pose proof (mempcpy_callee_args s0 sc F) as (P & Q & N).
 destruct F as [(MEM & SP & SI & DI & BP & RD & WR) DF].
 unfold memory_copy_memory,save_si_di_memory;rewrite MEM,P,Q,N,SP,SI,DI;psimpl;rewrite <-!msub_add_distr.
 change (copy_bytes (mempcpy_entry s0) (binary_arg2 s0) (cdecl_arg s0) (memory_copy_count s0) (mempcpy_seed s0)=mempcpy_endmem s0).
 unfold mempcpy_endmem;apply copy_bytes_sources;intros i I;apply mempcpy_entry_read;assumption.
Qed.
Lemma mempcpy_seed_outer:forall s0 off,off<=12 ->getmem 32 LittleE 4 (mempcpy_seed s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 off OFF;unfold mempcpy_seed,mempcpy_entry,mempcpy_m5,mempcpy_m4,mempcpy_m3.
 rewrite (N.add_comm off),!deep_stack_word_frame by (clear - OFF;lia).
 rewrite (N.add_comm (s0 R_ESP));apply mempcpy_m2_outer;exact OFF.
Qed.
Lemma mempcpy_endmem_outer:forall s0 off,mempcpy_pre s0 ->off<=12 ->
 getmem 32 LittleE 4 (mempcpy_endmem s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 off (_ & DF & DEST & _) OFF;unfold mempcpy_endmem;rewrite copy_bytes_frame;[apply mempcpy_seed_outer;exact OFF|].
 apply noverlap_symmetry;eapply noverlap_shrink;[|exact DEST].
 replace (off+s0 R_ESP) with (s0 R_ESP+off) by (clear;lia).
 rewrite msub_msub_distr,add_msub_l,mp2_add_l;rewrite N.mod_small by (clear - OFF;lia);clear - OFF;lia.
Qed.
Lemma mempcpy_endmem_bx:forall s0,mempcpy_pre s0 ->getmem 32 LittleE 4 (mempcpy_endmem s0) (msub 32 (s0 R_ESP) 4)=s0 R_EBX.
Proof.
 intros s0 PRE;unfold mempcpy_endmem;rewrite copy_bytes_frame.
 - unfold mempcpy_seed,mempcpy_entry,mempcpy_m5,mempcpy_m4,mempcpy_m3,mempcpy_m2,unary_m2,unary_m1.
   rewrite !deep_saved_word_frame by (clear;lia);apply saved_ebx_load;exact (proj1 PRE R_EBX 32 eq_refl).
 - apply noverlap_symmetry;eapply noverlap_shrink;[|exact (proj1 (proj2 (proj2 PRE)))].
   rewrite stack_depth_difference,msub_sub by (clear;lia);rewrite N.mod_small by (clear;lia);clear;lia.
Qed.
Lemma mempcpy_contents:forall s0,memory_copy_contents s0 (mempcpy_endmem s0).
Proof. intros s0 i I;apply copy_bytes_prefix;[pose proof (memory_copy_count_bound s0);lia|exact I]. Qed.
