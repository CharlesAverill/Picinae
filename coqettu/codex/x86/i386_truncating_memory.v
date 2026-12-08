(* Frozen original-source bounded copy, optional NUL and real strlcpy stack locals. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_string_copy i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_memory i386_byte_copy i386_byte_copy_word i386_bounded_copy i386_memory_copy i386_call_pair.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition truncating_copy_pre s0:=models x86typctx s0 /\
 ~overlap 32 (msub 32 (s0 R_ESP) 64) 80 (cdecl_arg s0) (memory_copy_count s0) /\
 forall k,nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 ~overlap 32 (msub 32 (s0 R_ESP) 64) 64 (binary_arg2 s0+k) 4 /\
 ~overlap 32 (cdecl_arg s0) (memory_copy_count s0) (binary_arg2 s0+k) 4.
Definition truncating_copy_seed s0 (h:option N):=match h with None=>save4_registers s0 |Some j=>
 setmem 32 LittleE 4 (setmem 32 LittleE 4 (save4_registers s0) (msub 32 (s0 R_ESP) 36)
 ((binary_arg2 s0+(memory_copy_count s0-1)) mod 2^32))
 (msub 32 (s0 R_ESP) 32) (memory_copy_count s0-1-j) end.
Definition truncating_copy_memory s0 h k z:=copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k z (truncating_copy_seed s0 h).
Definition truncating_copy_call_seed s0 h k:=setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4 (truncating_copy_seed s0 h) (msub 32 (s0 R_ESP) 48) 0x31583)
 (msub 32 (s0 R_ESP) 60) ((binary_arg2 s0+k) mod 2^32))
 (msub 32 (s0 R_ESP) 64) 0x31592.
Definition truncating_copy_endmem s0 h k:=copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k
 (negb (memory_copy_count s0=?0)) (truncating_copy_call_seed s0 h k).
Lemma truncating_copy_stack_protected:forall s0 depth,truncating_copy_pre s0 ->depth<=64 ->
 ~overlap 32 (cdecl_arg s0) (memory_copy_count s0) (msub 32 (s0 R_ESP) depth) 4.
Proof.
 intros s0 depth (_ & NO & _) DEP;apply noverlap_symmetry;eapply noverlap_shrink;[|exact NO].
 rewrite stack_depth_difference,msub_sub by (clear - DEP;lia);rewrite N.mod_small by (clear - DEP;lia);clear - DEP;lia.
Qed.
Lemma truncating_copy_source_word:forall s0 h k (z:bool),truncating_copy_pre s0 ->k+(if z then 1 else 0)<=memory_copy_count s0 ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 getmem 32 LittleE 4 (truncating_copy_memory s0 h k z) (binary_arg2 s0+k)=getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k).
Proof.
 intros s0 h k z (_ & DEST & SAFE) K PREFIX;destruct (SAFE k PREFIX) as [STACK SOURCE].
 unfold truncating_copy_memory;rewrite copy_maybe_zero_frame.
 - unfold truncating_copy_seed,save4_registers;destruct h;
   replace (binary_arg2 s0+k) with ((binary_arg2 s0+k)+0) by (clear;lia);
   rewrite !descending_stack_read with (total:=64) (n:=4) by (first[exact STACK|clear;lia]);reflexivity.
 - eapply noverlap_shrink;[|exact SOURCE];rewrite msub_diag;exact K.
Qed.
Lemma truncating_copy_source_byte:forall s0 h k (z:bool),truncating_copy_pre s0 ->k+(if z then 1 else 0)<=memory_copy_count s0 ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 getmem 32 LittleE 1 (truncating_copy_memory s0 h k z) (binary_arg2 s0+k)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k).
Proof.
 intros s0 h k z PRE K PREFIX;pose proof (truncating_copy_source_word s0 h k z PRE K PREFIX) as WORD.
 apply (f_equal (fun x=>x mod 2^(1*8))) in WORD;rewrite !getmem_mod in WORD;exact WORD.
Qed.
Lemma truncating_copy_move_stack:forall s0 h k (z:bool) depth value,truncating_copy_pre s0 ->k+(if z then 1 else 0)<=memory_copy_count s0 ->depth<=64 ->
 setmem 32 LittleE 4 (truncating_copy_memory s0 h k z) (msub 32 (s0 R_ESP) depth) value=
 copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k z
 (setmem 32 LittleE 4 (truncating_copy_seed s0 h) (msub 32 (s0 R_ESP) depth) value).
Proof.
 intros s0 h k z depth value PRE K DEP;unfold truncating_copy_memory;apply copy_maybe_zero_store_commute.
 eapply noverlap_shrink;[|exact (truncating_copy_stack_protected s0 depth PRE DEP)];rewrite msub_diag;exact K.
Qed.
Lemma truncating_copy_step1:forall s0 h k,setmem 32 LittleE 1 (truncating_copy_memory s0 h k false) (cdecl_arg s0+k)
 (getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k))=truncating_copy_memory s0 h (k+1) false.
Proof. intros;unfold truncating_copy_memory,copy_maybe_zero;rewrite copy_bytes_succ;reflexivity. Qed.
Lemma truncating_copy_step4:forall s0 h k,setmem 32 LittleE 4 (truncating_copy_memory s0 h k false) (cdecl_arg s0+k)
 (getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k))=truncating_copy_memory s0 h (k+4) false.
Proof. intros;apply copy_bytes_four. Qed.
Lemma truncating_copy_write_zero:forall s0 h k (z:bool),setmem 32 LittleE 1 (truncating_copy_memory s0 h k z) (cdecl_arg s0+k) 0=truncating_copy_memory s0 h k true.
Proof.
 intros s0 h k [|];unfold truncating_copy_memory,copy_maybe_zero,copy_terminated;[rewrite call_setmem_shadow|];reflexivity.
Qed.
Lemma truncating_copy_seed_outer:forall s0 h off,off<=12 ->
 getmem 32 LittleE 4 (truncating_copy_seed s0 h) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 h off OFF;unfold truncating_copy_seed,save4_registers;destruct h;
 rewrite (N.add_comm off),!deep_stack_word_frame by (clear - OFF;lia);reflexivity.
Qed.
Lemma truncating_copy_memory_outer:forall s0 h k (z:bool) off,truncating_copy_pre s0 ->k+(if z then 1 else 0)<=memory_copy_count s0 ->off<=12 ->
 getmem 32 LittleE 4 (truncating_copy_memory s0 h k z) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 h k z off (_ & DEST & _) K OFF;unfold truncating_copy_memory;rewrite copy_maybe_zero_frame;[apply truncating_copy_seed_outer;exact OFF|].
 apply noverlap_symmetry.
 assert (SLOT:~overlap 32 (off+s0 R_ESP) 4 (cdecl_arg s0) (memory_copy_count s0)).
 { eapply noverlap_shrink;[|exact DEST];replace (off+s0 R_ESP) with (s0 R_ESP+off) by (clear;lia).
   rewrite msub_msub_distr,add_msub_l,mp2_add_l;rewrite N.mod_small by (clear - OFF;lia);clear - OFF;lia. }
 apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;exact SLOT];rewrite msub_diag;exact K.
Qed.
