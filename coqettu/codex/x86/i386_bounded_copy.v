(* Bounded frozen-source copy, optional NUL store and optimized-loop history. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_deep_stack i386_stack4 i386_strings
 i386_binary_call i386_byte_copy i386_byte_copy_word i386_string_copy
 i386_memory i386_call_pair.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition bounded_copy_count s0:=getmem 32 LittleE 4 (s0 V_MEM32) (12+s0 R_ESP).
Definition bounded_copy_pre s0:=models x86typctx s0 /\s0 R_DF=0 /\
 ~overlap 32 (msub 32 (s0 R_ESP) 64) 68 (cdecl_arg s0) (bounded_copy_count s0) /\
 forall k,k<bounded_copy_count s0 ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 ~overlap 32 (msub 32 (s0 R_ESP) 64) 64 (binary_arg2 s0+k) 4 /\
 ~overlap 32 (cdecl_arg s0) k (binary_arg2 s0+k) 4.
Definition bounded_copy_init s0:=setmem 32 LittleE 4 (save4_registers s0) (msub 32 (s0 R_ESP) 32) 0xb4f9c.
Definition bounded_copy_seed s0 (h:option N):=match h with None=>bounded_copy_init s0
 |Some j=>setmem 32 LittleE 4 (bounded_copy_init s0) (msub 32 (s0 R_ESP) 36) (bounded_copy_count s0-j) end.
Definition bounded_copy_memory s0 h k:=copy_bytes (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k (bounded_copy_seed s0 h).
Definition bounded_copy_terminated s0 h k (z:bool):=if z then setmem 32 LittleE 1 (bounded_copy_memory s0 h k) (cdecl_arg s0+k) 0 else bounded_copy_memory s0 h k.
Definition bounded_copy_history k (h:option N):=match h with None=>True|Some j=>j<=k end.
Definition bounded_copy_stop s0 k:=k<=bounded_copy_count s0 /\nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k /\
 (k=bounded_copy_count s0 \/getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k)=0).
Lemma bounded_copy_count_bound:forall s0,bounded_copy_count s0<2^32.
Proof. intros;apply getmem_bound. Qed.
Lemma copy_bytes_store_commute:forall source q p k m a value,
 ~overlap 32 p k a 4 ->
 setmem 32 LittleE 4 (copy_bytes source q p k m) a value=
 copy_bytes source q p k (setmem 32 LittleE 4 m a value).
Proof.
 intros source q p k. induction k using N.peano_ind;intros m a value NO;[reflexivity|].
 replace (N.succ k) with (k+1) in * by lia. rewrite !copy_bytes_succ.
 rewrite setmem_swap.
 - rewrite IHk;[reflexivity|]. eapply noverlap_shrink;[|exact NO]. rewrite msub_diag;lia.
 - eapply noverlap_index_l;[exact NO|lia].
Qed.
Lemma bounded_copy_source_word:forall s0 h k,bounded_copy_pre s0 ->k<bounded_copy_count s0 ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 getmem 32 LittleE 4 (bounded_copy_memory s0 h k) (binary_arg2 s0+k)=
 getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k).
Proof.
 intros s0 h k (_ & _ & _ & SAFE) K PREFIX. destruct (SAFE k K PREFIX) as [STACK SOURCE].
 unfold bounded_copy_memory. rewrite (copy_bytes_frame _ _ _ _ _ _ _ SOURCE).
 unfold bounded_copy_seed,bounded_copy_init,save4_registers. destruct h;
 replace (binary_arg2 s0+k) with ((binary_arg2 s0+k)+0) by lia;
 rewrite !descending_stack_read with (total:=64) (n:=4) by (try exact STACK;lia);reflexivity.
Qed.
Lemma bounded_copy_source_byte:forall s0 h k,bounded_copy_pre s0 ->k<bounded_copy_count s0 ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 getmem 32 LittleE 1 (bounded_copy_memory s0 h k) (binary_arg2 s0+k)=
 getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k).
Proof.
 intros. pose proof (bounded_copy_source_word s0 h k H H0 H1) as WORD.
 apply (f_equal (fun a=>a mod 2^(1*8))) in WORD. rewrite !getmem_mod in WORD;exact WORD.
Qed.
Lemma bounded_copy_stack_protected:forall s0 depth,bounded_copy_pre s0 ->depth<=64 ->
 ~overlap 32 (cdecl_arg s0) (bounded_copy_count s0) (msub 32 (s0 R_ESP) depth) 4.
Proof.
 intros s0 depth (_ & _ & NO & _) DEP. apply noverlap_symmetry.
 eapply noverlap_shrink;[|exact NO]. rewrite stack_depth_difference,msub_sub by lia.
 rewrite N.mod_small by (clear - DEP;lia). clear - DEP;lia.
Qed.
Lemma bounded_copy_save_remaining:forall s0 h k,bounded_copy_pre s0 ->k<=bounded_copy_count s0 ->
 setmem 32 LittleE 4 (bounded_copy_memory s0 h k) (msub 32 (s0 R_ESP) 36) (bounded_copy_count s0-k)=
 bounded_copy_memory s0 (Some k) k.
Proof.
 intros s0 h k PRE K. unfold bounded_copy_memory. rewrite copy_bytes_store_commute.
 - unfold bounded_copy_seed. destruct h;[rewrite call_setmem_shadow|];reflexivity.
 - eapply noverlap_shrink;[|exact (bounded_copy_stack_protected s0 36 PRE ltac:(lia))]. rewrite msub_diag;clear - K;lia.
Qed.
Lemma bounded_copy_step1:forall s0 h k,
 setmem 32 LittleE 1 (bounded_copy_memory s0 h k) (cdecl_arg s0+k)
 (getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k))=bounded_copy_memory s0 h (k+1).
Proof. intros;unfold bounded_copy_memory;rewrite copy_bytes_succ;reflexivity. Qed.
Lemma bounded_copy_step4:forall s0 h k,
 setmem 32 LittleE 4 (bounded_copy_memory s0 h k) (cdecl_arg s0+k)
 (getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k))=bounded_copy_memory s0 h (k+4).
Proof. intros;apply copy_bytes_four. Qed.
Lemma byte_zero_store_preserves_zero:forall m a b,
 getmem 32 LittleE 1 m b=0 ->getmem 32 LittleE 1 (setmem 32 LittleE 1 m a 0) b=0.
Proof.
 intros m a b ZERO. destruct (N.eq_dec (a mod 2^32) (b mod 2^32)) as [EQ|NE].
 - rewrite <-(getmem_mod_l 32 LittleE 1 _ b).
   rewrite <-EQ,getmem_mod_l,getmem_setmem by lia;reflexivity.
 - rewrite getmem_noverlap;[exact ZERO|]. intros (i & j & I & J & E).
   assert (i=0 /\j=0) by (clear - I J;lia). destruct H;subst i j.
   rewrite !N.add_0_r in E. apply NE;symmetry;exact E.
Qed.
Lemma bounded_copy_terminated_source_zero:forall s0 h k z,bounded_copy_pre s0 ->k<bounded_copy_count s0 ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k)=0 ->
 getmem 32 LittleE 1 (bounded_copy_terminated s0 h k z) (binary_arg2 s0+k)=0.
Proof.
 intros s0 h k z PRE K PREFIX ZERO. unfold bounded_copy_terminated. destruct z.
 - apply byte_zero_store_preserves_zero. rewrite bounded_copy_source_byte by assumption;exact ZERO.
 - rewrite bounded_copy_source_byte by assumption;exact ZERO.
Qed.
Definition copy_maybe_zero source q p k (z:bool) base:=if z then copy_terminated source q p k base else copy_bytes source q p k base.
Lemma copy_maybe_zero_store_commute:forall source q p k (z:bool) m a value,
 ~overlap 32 p (k+if z then 1 else 0) a 4 ->
 setmem 32 LittleE 4 (copy_maybe_zero source q p k z m) a value=
 copy_maybe_zero source q p k z (setmem 32 LittleE 4 m a value).
Proof.
 intros source q p k z m a value NO. unfold copy_maybe_zero. destruct z.
 - unfold copy_terminated. rewrite setmem_swap.
   + rewrite copy_bytes_store_commute;[reflexivity|]. eapply noverlap_shrink;[|exact NO]. rewrite msub_diag;lia.
   + eapply noverlap_index_l;[exact NO|lia].
 - rewrite N.add_0_r in NO. apply copy_bytes_store_commute;exact NO.
Qed.
Definition bounded_copy_call_base s0 h k:=
 setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4 (bounded_copy_seed s0 h) (msub 32 (s0 R_ESP) 52) (bounded_copy_count s0-k))
 (msub 32 (s0 R_ESP) 56) 0)
 (msub 32 (s0 R_ESP) 60) ((cdecl_arg s0+k) mod 2^32))
 (msub 32 (s0 R_ESP) 64) 0x313e6.
Definition bounded_copy_pad_seed s0 h k di:=if 62<?(bounded_copy_count s0-k) then
 setmem 32 LittleE 4 (bounded_copy_call_base s0 h k) (msub 32 (s0 R_ESP) 52) di else bounded_copy_call_base s0 h k.
Definition bounded_copy_pad_memory s0 h k z:=copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k z (bounded_copy_call_base s0 h k).
Definition bounded_copy_full_seed s0 h k z di:=copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k z (bounded_copy_pad_seed s0 h k di).
Definition bounded_copy_result s0 h k di m:=
 (forall i,i<k ->getmem 32 LittleE 1 m (cdecl_arg s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+i)) /\
 (forall i,k<=i ->i<bounded_copy_count s0 ->getmem 32 LittleE 1 m (cdecl_arg s0+i)=0) /\
 memory_region_frame (bounded_copy_pad_seed s0 h k di) m (cdecl_arg s0) (bounded_copy_count s0).
Lemma bounded_copy_move_stack:forall s0 h k (z:bool) depth value,
 bounded_copy_pre s0 ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->depth<=64 ->
 setmem 32 LittleE 4 (bounded_copy_terminated s0 h k z) (msub 32 (s0 R_ESP) depth) value=
 copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k z
 (setmem 32 LittleE 4 (bounded_copy_seed s0 h) (msub 32 (s0 R_ESP) depth) value).
Proof.
 intros s0 h k z depth value PRE K DEP.
 change (setmem 32 LittleE 4 (copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k z (bounded_copy_seed s0 h)) (msub 32 (s0 R_ESP) depth) value=
 copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k z
 (setmem 32 LittleE 4 (bounded_copy_seed s0 h) (msub 32 (s0 R_ESP) depth) value)).
 apply copy_maybe_zero_store_commute. eapply noverlap_shrink;[|apply bounded_copy_stack_protected;assumption].
 rewrite msub_diag;exact K.
Qed.
Lemma bounded_copy_seed_outer:forall s0 h off,off<=12 ->
 getmem 32 LittleE 4 (bounded_copy_seed s0 h) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 h off OFF. unfold bounded_copy_seed,bounded_copy_init,save4_registers. destruct h;
 rewrite (N.add_comm off),!deep_stack_word_frame by (clear - OFF;lia);reflexivity.
Qed.
Lemma bounded_copy_pad_outer:forall s0 h k di off,off<=12 ->
 getmem 32 LittleE 4 (bounded_copy_pad_seed s0 h k di) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 h k di off OFF. unfold bounded_copy_pad_seed,bounded_copy_call_base.
 destruct (62<?bounded_copy_count s0-k);
 rewrite (N.add_comm off),!deep_stack_word_frame by (clear - OFF;lia);
 rewrite (N.add_comm (s0 R_ESP) off);apply bounded_copy_seed_outer;exact OFF.
Qed.
Lemma bounded_copy_seed_saved:forall s0 h depth,
 depth=4 \/depth=8 \/depth=12 \/depth=16 ->
 getmem 32 LittleE 4 (bounded_copy_seed s0 h) (msub 32 (s0 R_ESP) depth)=
 getmem 32 LittleE 4 (save4_registers s0) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 h depth D. unfold bounded_copy_seed,bounded_copy_init. destruct h;
 rewrite !deep_saved_word_frame by (clear - D;lia);reflexivity.
Qed.
Lemma bounded_copy_pad_saved:forall s0 h k di depth,
 depth=4 \/depth=8 \/depth=12 \/depth=16 ->
 getmem 32 LittleE 4 (bounded_copy_pad_seed s0 h k di) (msub 32 (s0 R_ESP) depth)=
 getmem 32 LittleE 4 (save4_registers s0) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 h k di depth D. unfold bounded_copy_pad_seed,bounded_copy_call_base.
 destruct (62<?bounded_copy_count s0-k);
 rewrite !deep_saved_word_frame by (clear - D;lia);apply bounded_copy_seed_saved;exact D.
Qed.
Lemma bounded_copy_result_stack:forall s0 h k di m depth,
 bounded_copy_pre s0 ->depth<=64 ->bounded_copy_result s0 h k di m ->
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (bounded_copy_pad_seed s0 h k di) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 h k di m depth PRE DEP (_ & _ & FRAME). apply FRAME;apply bounded_copy_stack_protected;assumption.
Qed.
Lemma copy_maybe_zero_frame:forall source q p k z m,
 memory_region_frame m (copy_maybe_zero source q p k z m) p (k+if z then 1 else 0).
Proof.
 intros source q p k z m. unfold copy_maybe_zero. destruct z.
 - apply copy_terminated_frame.
 - rewrite N.add_0_r;apply copy_bytes_frame.
Qed.
Lemma bounded_copy_pad_memory_word:forall s0 h k (z:bool) depth,
 bounded_copy_pre s0 ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->depth<=64 ->
 getmem 32 LittleE 4 (bounded_copy_pad_memory s0 h k z) (msub 32 (s0 R_ESP) depth)=
 getmem 32 LittleE 4 (bounded_copy_call_base s0 h k) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 h k z depth PRE K DEP. unfold bounded_copy_pad_memory. apply copy_maybe_zero_frame.
 eapply noverlap_shrink;[|apply bounded_copy_stack_protected;assumption]. rewrite msub_diag;exact K.
Qed.
Lemma bounded_copy_prefix_suffix:forall p n k i,n<2^32 ->k<=n ->i<k ->
 ~overlap 32 (p+k) (n-k) (p+i) 1.
Proof.
 intros p n k i N K I (u & v & U & V & EQ).
 assert (v=0) by (clear - V;lia). subst v. rewrite N.add_0_r in EQ.
 replace (p+k+u) with (p+(k+u)) in EQ by (clear;lia).
 apply (f_equal (fun a=>msub 32 a p)) in EQ. cbn beta in EQ.
 rewrite !msub_mod_l,!add_msub_l in EQ by reflexivity. rewrite !N.mod_small in EQ by lia. lia.
Qed.
