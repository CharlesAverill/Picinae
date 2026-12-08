Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy memset_support memset_proof i386_calls.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition bounded_copy_callee_frame s0 h k z sc:=
 sc V_MEM32=bounded_copy_pad_memory s0 h k z /\sc R_ESP=msub 32 (s0 R_ESP) 64 /\
 sc R_ESI=(cdecl_arg s0+k) mod 2^32 /\sc R_EBX=0xb4f9c /\sc R_DF=0 /\
 sc A_READ=s0 A_READ /\sc A_WRITE=s0 A_WRITE.
Lemma bounded_copy_callee_args:forall s0 h k (z:bool) sc,
 bounded_copy_pre s0 ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->
 bounded_copy_callee_frame s0 h k z sc ->
 cdecl_arg sc=(cdecl_arg s0+k) mod 2^32 /\memset_char sc=0 /\memset_count sc=bounded_copy_count s0-k.
Proof.
 intros s0 h k z sc PRE K (MEM & SP & SI & BX & DF & RD & WR).
 pose proof (bounded_copy_count_bound s0) as NBOUND.
 assert (KW:k<=bounded_copy_count s0) by (clear - K;destruct z;lia).
 assert (P:getmem 32 LittleE 4 (sc V_MEM32) (4+sc R_ESP)=(cdecl_arg s0+k) mod 2^32).
 { rewrite MEM,SP;psimpl. rewrite bounded_copy_pad_memory_word by (try exact PRE;try exact K;lia).
   unfold bounded_copy_call_base. rewrite deep_saved_word_frame by lia.
   rewrite getmem_setmem by lia;apply mp2_mod_mod. }
 assert (C:getmem 32 LittleE 4 (sc V_MEM32) (8+sc R_ESP)=0).
 { rewrite MEM,SP;psimpl. rewrite bounded_copy_pad_memory_word by (try exact PRE;try exact K;lia).
   unfold bounded_copy_call_base. rewrite !deep_saved_word_frame by lia.
   rewrite getmem_setmem by lia;reflexivity. }
 unfold cdecl_arg at 1. split;[exact P|]. split.
 - unfold memset_char. apply (f_equal (fun a=>a mod 2^(1*8))) in C. rewrite getmem_mod in C;exact C.
 - unfold memset_count. rewrite MEM,SP;psimpl. rewrite bounded_copy_pad_memory_word by (try exact PRE;try exact K;lia).
   unfold bounded_copy_call_base. rewrite !deep_saved_word_frame by lia.
   rewrite getmem_setmem by lia. apply N.mod_small;clear - NBOUND KW;lia.
Qed.
Lemma bounded_copy_callee_pre:forall s0 h k (z:bool) sc,
 bounded_copy_pre s0 ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->models x86typctx sc ->
 bounded_copy_callee_frame s0 h k z sc ->memset_pre sc.
Proof.
 intros s0 h k z sc PRE K MDL FRAME.
 destruct (bounded_copy_callee_args s0 h k z sc PRE K FRAME) as (P & C & N).
 destruct FRAME as (MEM & SP & SI & BX & DF & RD & WR).
 unfold memset_pre. rewrite P,N,SP,overlap_mod_r. split;[exact MDL|]. split;[exact DF|].
 pose proof (proj1 (proj2 (proj2 PRE))) as NO.
 assert (KW:k<=bounded_copy_count s0) by (clear - K;destruct z;lia).
 assert (SUFFIX:~overlap 32 (msub 32 (s0 R_ESP) 64) 68 (cdecl_arg s0+k) (bounded_copy_count s0-k)).
 { eapply noverlap_index_r;[exact NO|clear - KW;lia]. }
 eapply noverlap_shrink;[|exact SUFFIX]. rewrite msub_diag;lia.
Qed.
Lemma bounded_copy_callee_seed:forall s0 h k (z:bool) sc,
 bounded_copy_pre s0 ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->
 bounded_copy_callee_frame s0 h k z sc ->
 memset_seed sc=bounded_copy_full_seed s0 h k z (sc R_EDI).
Proof.
 intros s0 h k z sc PRE K FRAME.
 destruct (bounded_copy_callee_args s0 h k z sc PRE K FRAME) as (P & C & N).
 destruct FRAME as (MEM & SP & SI & BX & DF & RD & WR).
 unfold memset_seed,bounded_copy_full_seed,bounded_copy_pad_seed. rewrite N,MEM,SP;psimpl.
 destruct (62<?bounded_copy_count s0-k);[|reflexivity]. unfold bounded_copy_pad_memory.
 apply copy_maybe_zero_store_commute. eapply noverlap_shrink;
 [|exact (bounded_copy_stack_protected s0 52 PRE ltac:(lia))]. rewrite msub_diag;exact K.
Qed.
Lemma bounded_copy_callee_result:forall s0 h k (z:bool) sc m,
 bounded_copy_pre s0 ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->
 bounded_copy_callee_frame s0 h k z sc ->memset_result sc m ->bounded_copy_result s0 h k (sc R_EDI) m.
Proof.
 intros s0 h k z sc m PRE K FRAME (FILL & OUTSIDE).
 destruct (bounded_copy_callee_args s0 h k z sc PRE K FRAME) as (P & C & N).
 rewrite P,C,N in FILL. rewrite P,N in OUTSIDE.
 rewrite (bounded_copy_callee_seed s0 h k z sc PRE K FRAME) in OUTSIDE.
 pose proof (bounded_copy_count_bound s0) as NBOUND.
 assert (KW:k<=bounded_copy_count s0) by (clear - K;destruct z;lia).
 unfold bounded_copy_result. split;[|split].
 - intros i I. rewrite OUTSIDE.
   + unfold bounded_copy_full_seed,copy_maybe_zero. destruct z.
     * apply copy_terminated_prefix;clear - NBOUND KW I;lia.
     * apply copy_bytes_prefix;clear - NBOUND KW I;lia.
   + rewrite overlap_mod_l. apply bounded_copy_prefix_suffix with (n:=bounded_copy_count s0);assumption.
 - intros i LO HI. pose proof (FILL (i-k) ltac:(clear - LO HI;lia)) as BYTE.
   psimpl in BYTE. replace (cdecl_arg s0+k+(i-k)) with (cdecl_arg s0+i) in BYTE by (clear - LO;lia).
   exact BYTE.
 - intros a count NO. rewrite OUTSIDE.
   + unfold bounded_copy_full_seed. apply copy_maybe_zero_frame.
     eapply noverlap_shrink;[|exact NO]. rewrite msub_diag;exact K.
   + rewrite overlap_mod_l. eapply noverlap_shrink;[|exact NO]. rewrite add_msub_l.
     pose proof (mp2_mod_le k 32);clear - KW H;lia.
Qed.
