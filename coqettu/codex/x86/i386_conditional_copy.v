(* Original-memory conditional copying, exact stack locals and executed history. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_bits i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_memory i386_byte_copy i386_byte_copy_word i386_bounded_copy i386_call_pair i386_byte_search i386_search_arith.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition conditional_copy_count s0:=getmem 32 LittleE 4 (s0 V_MEM32) (16+s0 R_ESP).
Definition conditional_copy_char s0:=getmem 32 LittleE 1 (s0 V_MEM32) (12+s0 R_ESP).
Definition conditional_copy_pre s0:=models x86typctx s0 /\
 ~overlap 32 (msub 32 (s0 R_ESP) 28) 32 (cdecl_arg s0) (conditional_copy_count s0) /\
 ~overlap 32 (msub 32 (s0 R_ESP) 28) 28 (binary_arg2 s0) (conditional_copy_count s0) /\
 ~overlap 32 (cdecl_arg s0) (conditional_copy_count s0) (binary_arg2 s0) (conditional_copy_count s0).
Definition conditional_copy_seed s0 (h:option N):=match h with None=>save4_registers s0 |Some j=>
 setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4 (save4_registers s0) (msub 32 (s0 R_ESP) 20) (repeated_byte32 (conditional_copy_char s0)))
 (msub 32 (s0 R_ESP) 28) ((binary_arg2 s0+conditional_copy_count s0) mod 2^32))
 (msub 32 (s0 R_ESP) 24) (conditional_copy_count s0-j) end.
Definition conditional_copy_memory s0 h k:=copy_bytes (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k (conditional_copy_seed s0 h).
Definition conditional_copy_reference s0 h k:=s0[V_MEM32:=conditional_copy_memory s0 h k].
Definition conditional_copy_frame s0 h k s:=s V_MEM32=conditional_copy_memory s0 h k /\s R_ESP=msub 32 (s0 R_ESP) 28 /\
 s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition conditional_copy_history k (h:option N):=match h with None=>True |Some j=>j<=k end.
Definition conditional_copy_stop s0 copied result:=
 (copied=conditional_copy_count s0 /\nonmatching_prefix (s0 V_MEM32) (binary_arg2 s0) (conditional_copy_char s0) copied /\result=0) \/
 (exists j,copied=j+1 /\j<conditional_copy_count s0 /\nonmatching_prefix (s0 V_MEM32) (binary_arg2 s0) (conditional_copy_char s0) j /\
 getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+j)=conditional_copy_char s0 /\result=(cdecl_arg s0+j+1) mod 2^32).
Lemma conditional_copy_count_bound:forall s0,conditional_copy_count s0<2^32.
Proof. intros;apply getmem_bound. Qed.
Lemma conditional_copy_char_bound:forall s0,conditional_copy_char s0<256.
Proof. intros;apply (getmem_bound 32 LittleE 1). Qed.
Lemma conditional_copy_source_read:forall s0 h k len,conditional_copy_pre s0 ->k+len<=conditional_copy_count s0 ->
 getmem 32 LittleE len (conditional_copy_memory s0 h k) (binary_arg2 s0+k)=getmem 32 LittleE len (s0 V_MEM32) (binary_arg2 s0+k).
Proof.
 intros s0 h k len (_ & DEST & STACK & SOURCE) FIT;unfold conditional_copy_memory.
 assert (COPYNO:~overlap 32 (cdecl_arg s0) k (binary_arg2 s0+k) len).
 { apply noverlap_symmetry;apply (noverlap_index_l 32 (binary_arg2 s0) (conditional_copy_count s0) (cdecl_arg s0) k k len).
   - apply noverlap_symmetry;eapply noverlap_shrink;[|exact SOURCE];rewrite msub_diag;clear - FIT;lia.
   - exact FIT. }
 rewrite (copy_bytes_frame _ _ _ _ _ _ _ COPYNO).
 unfold conditional_copy_seed,save4_registers;destruct h;
 rewrite !descending_stack_read with (total:=28) (n:=conditional_copy_count s0) (off:=k) by (first[exact STACK|exact FIT|clear;lia]);reflexivity.
Qed.
Lemma conditional_copy_step1:forall s0 h k,setmem 32 LittleE 1 (conditional_copy_memory s0 h k) (cdecl_arg s0+k)
 (getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k))=conditional_copy_memory s0 h (k+1).
Proof. intros;unfold conditional_copy_memory;rewrite copy_bytes_succ;reflexivity. Qed.
Lemma conditional_copy_step4:forall s0 h k,setmem 32 LittleE 4 (conditional_copy_memory s0 h k) (cdecl_arg s0+k)
 (getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k))=conditional_copy_memory s0 h (k+4).
Proof. intros;apply copy_bytes_four. Qed.
Lemma conditional_copy_stack_protected:forall s0 depth,conditional_copy_pre s0 ->depth<=28 ->
 ~overlap 32 (cdecl_arg s0) (conditional_copy_count s0) (msub 32 (s0 R_ESP) depth) 4.
Proof.
 intros s0 depth (_ & NO & _) DEP;apply noverlap_symmetry.
 eapply noverlap_shrink;[|exact NO];rewrite stack_depth_difference,msub_sub by (clear - DEP;lia).
 rewrite N.mod_small by (clear - DEP;lia);clear - DEP;lia.
Qed.
Lemma conditional_copy_move_stack:forall s0 k depth value m,conditional_copy_pre s0 ->k<=conditional_copy_count s0 ->depth<=28 ->
 setmem 32 LittleE 4 (copy_bytes (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k m) (msub 32 (s0 R_ESP) depth) value=
 copy_bytes (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth) value).
Proof.
 intros s0 k depth value m PRE K DEP;apply copy_bytes_store_commute.
 eapply noverlap_shrink;[|exact (conditional_copy_stack_protected s0 depth PRE DEP)];rewrite msub_diag;exact K.
Qed.
Lemma conditional_copy_setup_memory:forall s0 k,conditional_copy_pre s0 ->k<=conditional_copy_count s0 ->
 setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4 (conditional_copy_memory s0 None k) (msub 32 (s0 R_ESP) 20) (repeated_byte32 (conditional_copy_char s0)))
 (msub 32 (s0 R_ESP) 28) (binary_arg2 s0+conditional_copy_count s0))
 (msub 32 (s0 R_ESP) 24) (conditional_copy_count s0-k)=conditional_copy_memory s0 (Some k) k.
Proof.
 intros s0 k PRE K;unfold conditional_copy_memory;rewrite !conditional_copy_move_stack by (first[exact PRE|exact K|clear;lia]);unfold conditional_copy_seed;rewrite setmem_mod_r;reflexivity.
Qed.
Lemma conditional_copy_save_remaining:forall s0 j k,conditional_copy_pre s0 ->k<=conditional_copy_count s0 ->
 setmem 32 LittleE 4 (conditional_copy_memory s0 (Some j) k) (msub 32 (s0 R_ESP) 24) (conditional_copy_count s0-k)=conditional_copy_memory s0 (Some k) k.
Proof.
 intros s0 j k PRE K;unfold conditional_copy_memory;rewrite conditional_copy_move_stack by (first[exact PRE|exact K|clear;lia]).
 unfold conditional_copy_seed;rewrite call_setmem_shadow;reflexivity.
Qed.
Lemma conditional_copy_seed_outer:forall s0 h off,off<=16 ->
 getmem 32 LittleE 4 (conditional_copy_seed s0 h) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 h off OFF;unfold conditional_copy_seed,save4_registers;destruct h;
 rewrite (N.add_comm off),!deep_stack_word_frame by (clear - OFF;lia);reflexivity.
Qed.
Lemma conditional_copy_seed_saved:forall s0 h depth,depth=4 \/depth=8 \/depth=12 \/depth=16 ->
 getmem 32 LittleE 4 (conditional_copy_seed s0 h) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (save4_registers s0) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 h depth D;unfold conditional_copy_seed;destruct h;
 rewrite ?deep_saved_word_frame by (clear - D;lia);reflexivity.
Qed.
Lemma conditional_copy_saved_slot:forall s0 h k depth,conditional_copy_pre s0 ->k<=conditional_copy_count s0 ->depth<=28 ->
 getmem 32 LittleE 4 (conditional_copy_memory s0 h k) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (conditional_copy_seed s0 h) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 h k depth PRE K DEP;unfold conditional_copy_memory;apply copy_bytes_frame.
 eapply noverlap_shrink;[|exact (conditional_copy_stack_protected s0 depth PRE DEP)];rewrite msub_diag;exact K.
Qed.
Lemma conditional_copy_return_address:forall s0 h k,conditional_copy_pre s0 ->k<=conditional_copy_count s0 ->
 getmem 32 LittleE 4 (conditional_copy_memory s0 h k) (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
 intros s0 h k PRE K;pose proof (conditional_copy_saved_slot s0 h k 0 PRE K ltac:(clear;lia)) as RA.
 rewrite msub_0_r,!getmem_mod_l in RA;pose proof (conditional_copy_seed_outer s0 h 0 ltac:(clear;lia)) as OLD.
 rewrite N.add_0_l in OLD;rewrite OLD in RA;exact RA.
Qed.
Lemma conditional_copy_local_char:forall s0 h k,conditional_copy_pre s0 ->k<=conditional_copy_count s0 ->
 getmem 32 LittleE 4 (conditional_copy_memory s0 (Some h) k) (msub 32 (s0 R_ESP) 20)=repeated_byte32 (conditional_copy_char s0).
Proof.
 intros s0 h k PRE K;rewrite conditional_copy_saved_slot by (first[exact PRE|exact K|clear;lia]);unfold conditional_copy_seed.
 rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply repeated_byte32_bound;apply conditional_copy_char_bound.
Qed.
Lemma conditional_copy_local_end:forall s0 h k,conditional_copy_pre s0 ->k<=conditional_copy_count s0 ->
 getmem 32 LittleE 4 (conditional_copy_memory s0 (Some h) k) (msub 32 (s0 R_ESP) 28)=(binary_arg2 s0+conditional_copy_count s0) mod 2^32.
Proof.
 intros s0 h k PRE K;rewrite conditional_copy_saved_slot by (first[exact PRE|exact K|clear;lia]);unfold conditional_copy_seed.
 rewrite deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);rewrite N.mod_mod by (clear;discriminate);reflexivity.
Qed.
Lemma conditional_copy_local_remaining:forall s0 h k,conditional_copy_pre s0 ->h<=conditional_copy_count s0 ->k<=conditional_copy_count s0 ->
 getmem 32 LittleE 4 (conditional_copy_memory s0 (Some h) k) (msub 32 (s0 R_ESP) 24)=conditional_copy_count s0-h.
Proof.
 intros s0 h k PRE H K;rewrite conditional_copy_saved_slot by (first[exact PRE|exact K|clear;lia]);unfold conditional_copy_seed.
 rewrite getmem_setmem by (clear;lia);apply N.mod_small;pose proof (conditional_copy_count_bound s0);clear - H H0;lia.
Qed.
Definition conditional_copy_contents s0 k m:=forall i,i<k ->getmem 32 LittleE 1 m (cdecl_arg s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+i).
Lemma conditional_copy_contents_result:forall s0 h k,k<=conditional_copy_count s0 ->conditional_copy_contents s0 k (conditional_copy_memory s0 h k).
Proof.
 intros s0 h k K i I;apply copy_bytes_prefix;[pose proof (conditional_copy_count_bound s0);clear - K H;lia|exact I].
Qed.

Lemma conditional_copy_repeated_product:forall c,c<256 ->scast 32 64 c*scast 32 64 16843009=repeated_byte32 c.
Proof.
 intros c C;change (scast 32 64 c*16843009=repeated_byte32 c).
 unfold scast;rewrite toZ32_small by (clear - C;lia);rewrite ofZ_N2Z.
 rewrite (N.mod_small c (2^64)) by (clear - C;lia);reflexivity.
Qed.
