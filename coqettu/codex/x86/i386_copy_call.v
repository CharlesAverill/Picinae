(* Own direct two-argument copying call: original-memory transport and exact frame. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_deep_stack i386_stack4 i386_strings
 i386_binary_call i386_byte_copy i386_byte_copy_word i386_string_copy.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strcpy_m1 s0:=setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 24) (binary_arg2 s0).
Definition strcpy_m2 s0:=setmem 32 LittleE 4 (strcpy_m1 s0) (msub 32 (s0 R_ESP) 28) (cdecl_arg s0).
Definition strcpy_entry s0:=setmem 32 LittleE 4 (strcpy_m2 s0) (msub 32 (s0 R_ESP) 32) 0x76092.
Definition strcpy_seed s0:=setmem 32 LittleE 4
 (setmem 32 LittleE 4 (strcpy_entry s0) (msub 32 (s0 R_ESP) 36) (s0 R_ESI))
 (msub 32 (s0 R_ESP) 40) (s0 R_EBX).
Definition strcpy_endmem s0 k:=copy_terminated (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k (strcpy_seed s0).
Definition strcpy_pre s0:=models x86typctx s0 /\ forall k,
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 ~overlap 32 (msub 32 (s0 R_ESP) 40) 56 (cdecl_arg s0) (k+1) /\
 ~overlap 32 (msub 32 (s0 R_ESP) 40) 40 (binary_arg2 s0+k) 4 /\
 ~overlap 32 (cdecl_arg s0) k (binary_arg2 s0+k) 4.
Definition copy_call_frame s0 m depth s:=
 s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\s R_EBX=s0 R_EBX /\
 s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\
 s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE.
Lemma strcpy_entry_outer:forall s0 off,off<=12 ->
 getmem 32 LittleE 4 (strcpy_entry s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 off OFF. unfold strcpy_entry,strcpy_m2,strcpy_m1. rewrite (N.add_comm off),!deep_stack_word_frame by lia. reflexivity.
Qed.
Lemma strcpy_callee_args:forall s0 sc,copy_call_frame s0 (strcpy_entry s0) 32 sc ->
 cdecl_arg sc=cdecl_arg s0 /\binary_arg2 sc=binary_arg2 s0.
Proof.
 intros s0 sc (MEM & SP & BX & SI & DI & BP & RD & WR).
 unfold cdecl_arg at 1. unfold binary_arg2 at 1. rewrite MEM,SP;psimpl.
 unfold strcpy_entry,strcpy_m2,strcpy_m1.
 split;rewrite !deep_saved_word_frame by lia;rewrite getmem_setmem by lia;apply N.mod_small.
 - unfold cdecl_arg;apply getmem_bound.
 - unfold binary_arg2;apply getmem_bound.
Qed.
Lemma strcpy_entry_word:forall s0 k,strcpy_pre s0 ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 getmem 32 LittleE 4 (strcpy_entry s0) (binary_arg2 s0+k)=getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k).
Proof.
 intros s0 k [_ SAFE] P. destruct (SAFE k P) as (_ & NO & _).
 unfold strcpy_entry,strcpy_m2,strcpy_m1.
 replace (binary_arg2 s0+k) with ((binary_arg2 s0+k)+0) by lia.
 rewrite !descending_stack_read with (total:=40) (n:=4) by (try exact NO;lia). reflexivity.
Qed.
Lemma strcpy_entry_byte:forall s0 k,strcpy_pre s0 ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 getmem 32 LittleE 1 (strcpy_entry s0) (binary_arg2 s0+k)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k).
Proof.
 intros. pose proof (strcpy_entry_word s0 k H H0) as WORD.
 apply (f_equal (fun a=>a mod 2^(1*8))) in WORD. rewrite !getmem_mod in WORD. exact WORD.
Qed.
Lemma strcpy_prefix_back:forall s0 k,strcpy_pre s0 ->
 nonzero_prefix (strcpy_entry s0) (binary_arg2 s0) k ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k.
Proof.
 intros s0 k PRE P. unfold nonzero_prefix in *.
 eapply conditional_prefix_transfer;[|exact P]. intros j NZ. apply strcpy_entry_byte;assumption.
Qed.
Lemma strcpy_callee_pre:forall s0 sc,strcpy_pre s0 ->models x86typctx sc ->
 copy_call_frame s0 (strcpy_entry s0) 32 sc ->string_copy_pre sc.
Proof.
 intros s0 sc PRE MDL F. pose proof (strcpy_callee_args s0 sc F) as [P Q].
 destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
 split;[exact MDL|]. intros k PREFIX. rewrite MEM,Q in PREFIX.
 pose proof (strcpy_prefix_back s0 k PRE PREFIX) as ORIGINAL.
 destruct (proj2 PRE k ORIGINAL) as (DEST & SOURCE & DIS).
 rewrite P,Q,SP;psimpl. rewrite N.add_comm in DEST. split;[|split].
 - eapply noverlap_shrink;[|exact DEST]. rewrite msub_diag;lia.
 - eapply noverlap_shrink;[|exact SOURCE]. rewrite msub_diag;lia.
 - exact DIS.
Qed.
Lemma copy_bytes_sources:forall a b q p k m,
 (forall i,i<k ->getmem 32 LittleE 1 a (q+i)=getmem 32 LittleE 1 b (q+i)) ->
 copy_bytes a q p k m=copy_bytes b q p k m.
Proof.
 intros a b q p k. induction k using N.peano_ind;intros m READ;[reflexivity|].
 replace (N.succ k) with (k+1) in * by lia. rewrite !copy_bytes_succ.
 rewrite IHk by (intros i I;apply READ;clear - I;lia).
 rewrite READ by lia. reflexivity.
Qed.
Lemma strcpy_callee_endmem:forall s0 sc k,strcpy_pre s0 ->
 copy_call_frame s0 (strcpy_entry s0) 32 sc ->
 nonzero_prefix (sc V_MEM32) (binary_arg2 sc) k ->
 string_copy_endmem sc k=strcpy_endmem s0 k.
Proof.
 intros s0 sc k PRE F PREFIX. pose proof (strcpy_callee_args s0 sc F) as [P Q].
 destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
 rewrite MEM,Q in PREFIX. pose proof (strcpy_prefix_back s0 k PRE PREFIX) as ORIGINAL.
 unfold string_copy_endmem,strcpy_endmem,copy_terminated,save_si_bx_memory.
 rewrite MEM,P,Q,SP,SI,BX;psimpl. rewrite <-!msub_add_distr. fold (strcpy_seed s0).
 apply f_equal with (f:=fun m=>setmem 32 LittleE 1 m (cdecl_arg s0+k) 0).
 apply copy_bytes_sources.
 intros i I. apply strcpy_entry_byte;[exact PRE|]. intros j J. apply ORIGINAL;clear - I J;lia.
Qed.
Lemma strcpy_callee_first:forall s0 sc k,strcpy_pre s0 ->
 copy_call_frame s0 (strcpy_entry s0) 32 sc ->first_nul (sc V_MEM32) (binary_arg2 sc) k ->
 first_nul (s0 V_MEM32) (binary_arg2 s0) k.
Proof.
 intros s0 sc k PRE F (BOUND & PREFIX & ZERO). pose proof (strcpy_callee_args s0 sc F) as [P Q].
 destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR). rewrite MEM,Q in PREFIX,ZERO.
 pose proof (strcpy_prefix_back s0 k PRE PREFIX) as ORIGINAL. split;[exact BOUND|].
 split;[exact ORIGINAL|]. rewrite strcpy_entry_byte in ZERO by assumption. exact ZERO.
Qed.
Lemma strcpy_endmem_stack:forall s0 k off,strcpy_pre s0 ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->off<=12 ->
 getmem 32 LittleE 4 (strcpy_endmem s0 k) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 k off PRE PREFIX OFF. unfold strcpy_endmem. rewrite copy_terminated_frame.
 - unfold strcpy_seed. rewrite (N.add_comm off),!deep_stack_word_frame by lia.
   rewrite (N.add_comm (s0 R_ESP) off). apply strcpy_entry_outer;exact OFF.
 - apply noverlap_symmetry. eapply noverlap_shrink;[|exact (proj1 (proj2 PRE k PREFIX))].
   replace (off+s0 R_ESP) with (s0 R_ESP+off) by lia.
   rewrite msub_msub_distr,add_msub_l,mp2_add_l. rewrite N.mod_small by lia. lia.
Qed.
Lemma strcpy_contents:forall s0 k,strcpy_pre s0 ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 string_copy_contents s0 k (strcpy_endmem s0 k).
Proof.
 intros s0 k PRE PREFIX. destruct (noverlap_sep 32 _ _ _ _ (proj1 (proj2 PRE k PREFIX))) as [LE|ZERO];[|discriminate].
 pose proof (msub_lt 32 (msub 32 (s0 R_ESP) 40) (cdecl_arg s0)).
 unfold string_copy_contents,strcpy_endmem. split.
 - intros i I. apply copy_terminated_prefix;lia.
 - apply copy_terminated_zero.
Qed.
