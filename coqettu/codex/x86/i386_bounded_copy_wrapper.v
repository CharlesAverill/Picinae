(* Direct bounded-copy wrapper: transport all copied bytes to original memory. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_copy_call.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition strncpy_m1 s0:=setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 20) (bounded_copy_count s0).
Definition strncpy_m2 s0:=setmem 32 LittleE 4 (strncpy_m1 s0) (msub 32 (s0 R_ESP) 24) (binary_arg2 s0).
Definition strncpy_m3 s0:=setmem 32 LittleE 4 (strncpy_m2 s0) (msub 32 (s0 R_ESP) 28) (cdecl_arg s0).
Definition strncpy_entry s0:=setmem 32 LittleE 4 (strncpy_m3 s0) (msub 32 (s0 R_ESP) 32) 0x762f8.
Definition strncpy_callee s0:=s0[V_MEM32:=strncpy_entry s0][R_ESP:=msub 32 (s0 R_ESP) 32].
Definition strncpy_seed s0 h k di:=bounded_copy_pad_seed (strncpy_callee s0) h k di.
Definition strncpy_result s0 h k di m:=
 (forall i,i<k ->getmem 32 LittleE 1 m (cdecl_arg s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+i)) /\
 (forall i,k<=i ->i<bounded_copy_count s0 ->getmem 32 LittleE 1 m (cdecl_arg s0+i)=0) /\
 memory_region_frame (strncpy_seed s0 h k di) m (cdecl_arg s0) (bounded_copy_count s0).
Definition strncpy_pre s0:=models x86typctx s0 /\s0 R_DF=0 /\
 ~overlap 32 (msub 32 (s0 R_ESP) 96) 112 (cdecl_arg s0) (bounded_copy_count s0) /\
 forall k,k<bounded_copy_count s0 ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 ~overlap 32 (msub 32 (s0 R_ESP) 96) 96 (binary_arg2 s0+k) 4 /\
 ~overlap 32 (cdecl_arg s0) k (binary_arg2 s0+k) 4.
Lemma strncpy_reference_frame:forall s0,copy_call_frame s0 (strncpy_entry s0) 32 (strncpy_callee s0).
Proof. intros;unfold copy_call_frame,strncpy_callee;psimpl;repeat split;reflexivity. Qed.
Lemma strncpy_callee_args:forall s0 sc,copy_call_frame s0 (strncpy_entry s0) 32 sc ->
 cdecl_arg sc=cdecl_arg s0 /\binary_arg2 sc=binary_arg2 s0 /\bounded_copy_count sc=bounded_copy_count s0.
Proof.
 intros s0 sc (MEM & SP & BX & SI & DI & BP & RD & WR).
 unfold cdecl_arg at 1;unfold binary_arg2 at 1;unfold bounded_copy_count at 1.
 rewrite MEM,SP;psimpl. unfold strncpy_entry,strncpy_m3,strncpy_m2,strncpy_m1.
 repeat split;rewrite !deep_saved_word_frame by lia;rewrite getmem_setmem by lia;
 apply N.mod_small;apply getmem_bound.
Qed.
Lemma strncpy_entry_word:forall s0 k,strncpy_pre s0 ->k<bounded_copy_count s0 ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 getmem 32 LittleE 4 (strncpy_entry s0) (binary_arg2 s0+k)=getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k).
Proof.
 intros s0 k (_ & _ & _ & SAFE) K PREFIX. destruct (SAFE k K PREFIX) as [NO _].
 unfold strncpy_entry,strncpy_m3,strncpy_m2,strncpy_m1.
 replace (binary_arg2 s0+k) with ((binary_arg2 s0+k)+0) by lia.
 rewrite !descending_stack_read with (total:=96) (n:=4) by (try exact NO;lia). reflexivity.
Qed.
Lemma strncpy_entry_byte:forall s0 k,strncpy_pre s0 ->k<bounded_copy_count s0 ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 getmem 32 LittleE 1 (strncpy_entry s0) (binary_arg2 s0+k)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k).
Proof.
 intros. pose proof (strncpy_entry_word s0 k H H0 H1) as WORD.
 apply (f_equal (fun a=>a mod 2^(1*8))) in WORD;rewrite !getmem_mod in WORD;exact WORD.
Qed.
Lemma conditional_prefix_transfer_bounded:forall (r1 r2:N->N) n,
 (forall j,j<n ->(forall i,i<j ->r1 i<>0) ->r2 j=r1 j) ->
 forall k,k<=n ->(forall i,i<k ->r2 i<>0) ->forall i,i<k ->r1 i<>0.
Proof.
 intros r1 r2 n READ k. induction k using N.peano_ind;intros K P i I;[clear - I;lia|].
 assert (OLD:forall j,j<k ->r1 j<>0).
 { apply IHk;[clear - K;lia|intros j J;apply P;clear - J;lia]. }
 destruct (N.lt_ge_cases i k) as [LT|GE];[apply OLD;exact LT|].
 replace i with k by (clear - I GE;lia).
 rewrite <-(READ k ltac:(clear - K;lia) OLD). apply P;lia.
Qed.
Lemma strncpy_prefix_back:forall s0 k,strncpy_pre s0 ->k<=bounded_copy_count s0 ->
 nonzero_prefix (strncpy_entry s0) (binary_arg2 s0) k ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k.
Proof.
 intros s0 k PRE K PREFIX. unfold nonzero_prefix in *.
 eapply conditional_prefix_transfer_bounded with (n:=bounded_copy_count s0);[|exact K|exact PREFIX].
 intros j J P. apply strncpy_entry_byte;assumption.
Qed.
Lemma strncpy_nested_pre:forall s0 sc,strncpy_pre s0 ->models x86typctx sc ->
 copy_call_frame s0 (strncpy_entry s0) 32 sc ->sc R_DF=0 ->bounded_copy_pre sc.
Proof.
 intros s0 sc PRE MDL F DF. destruct (strncpy_callee_args s0 sc F) as (P & Q & N).
 destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
 split;[exact MDL|]. split;[exact DF|]. split.
 - rewrite P,N,SP;psimpl. pose proof (proj1 (proj2 (proj2 PRE))) as NO.
   eapply noverlap_shrink;[|exact NO]. rewrite msub_diag;lia.
 - intros k K PREFIX. rewrite MEM,Q in PREFIX. rewrite N in K.
   pose proof (strncpy_prefix_back s0 k PRE ltac:(set (n:=bounded_copy_count s0) in *;clearbody n;clear - K;lia) PREFIX) as ORIGINAL.
   destruct (proj2 (proj2 (proj2 PRE)) k K ORIGINAL) as [STACK DIS].
   rewrite P,Q,SP;psimpl. split;[|exact DIS].
   eapply noverlap_shrink;[|exact STACK]. rewrite msub_diag;lia.
Qed.
Lemma strncpy_seed_transport:forall s0 sc h k di,copy_call_frame s0 (strncpy_entry s0) 32 sc ->
 bounded_copy_pad_seed sc h k di=strncpy_seed s0 h k di.
Proof.
 intros s0 sc h k di F.
 destruct (strncpy_callee_args s0 sc F) as (P & Q & N).
 destruct (strncpy_callee_args s0 (strncpy_callee s0) (strncpy_reference_frame s0)) as (P0 & Q0 & N0).
 destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
 unfold strncpy_seed,bounded_copy_pad_seed,bounded_copy_call_base,bounded_copy_seed,bounded_copy_init,save4_registers.
 rewrite P,N,P0,N0. destruct h;unfold strncpy_callee;simpl_stores;rewrite MEM,SP,BX,SI,DI,BP;psimpl;reflexivity.
Qed.
Lemma strncpy_stop_transport:forall s0 sc k,strncpy_pre s0 ->copy_call_frame s0 (strncpy_entry s0) 32 sc ->
 bounded_copy_stop sc k ->bounded_copy_stop s0 k.
Proof.
 intros s0 sc k PRE F (K & PREFIX & STOP). destruct (strncpy_callee_args s0 sc F) as (P & Q & N).
 destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
 rewrite N in K;rewrite MEM,Q in PREFIX. pose proof (strncpy_prefix_back s0 k PRE K PREFIX) as ORIGINAL.
 split;[exact K|]. split;[exact ORIGINAL|].
 destruct (N.eq_dec k (bounded_copy_count s0)) as [DONE|NE];[left;exact DONE|]. right.
 destruct STOP as [DONE|ZERO];[rewrite N in DONE;contradiction|].
 rewrite MEM,Q in ZERO. rewrite strncpy_entry_byte in ZERO by
 (try exact PRE;try exact ORIGINAL;set (n:=bounded_copy_count s0) in *;clearbody n;clear - K NE;lia). exact ZERO.
Qed.
Lemma strncpy_result_transport:forall s0 sc h k di m,strncpy_pre s0 ->copy_call_frame s0 (strncpy_entry s0) 32 sc ->
 bounded_copy_stop sc k ->bounded_copy_result sc h k di m ->strncpy_result s0 h k di m.
Proof.
 intros s0 sc h k di m PRE F STOP (PREFIX & ZERO & FRAME).
 pose proof (strncpy_stop_transport s0 sc k PRE F STOP) as (K & ORIGINAL & END).
 destruct (strncpy_callee_args s0 sc F) as (P & Q & N).
 rewrite (strncpy_seed_transport s0 sc h k di F),P,N in FRAME.
 destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
 rewrite P,Q,MEM in PREFIX;rewrite P,N in ZERO. split;[|exact (conj ZERO FRAME)].
 intros i I. rewrite PREFIX by exact I. apply strncpy_entry_byte;[exact PRE| |].
 - set (n:=bounded_copy_count s0) in *;clearbody n;clear - K I;lia.
 - intros j J;apply ORIGINAL;clear - I J;lia.
Qed.
Lemma strncpy_seed_outer:forall s0 h k di off,off<=12 ->
 getmem 32 LittleE 4 (strncpy_seed s0 h k di) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 h k di off OFF. unfold strncpy_seed,bounded_copy_pad_seed.
 destruct (62<?bounded_copy_count (strncpy_callee s0)-k);
 unfold bounded_copy_call_base,bounded_copy_seed,bounded_copy_init,save4_registers;destruct h;
 unfold strncpy_callee;simpl_stores;rewrite <-!msub_add_distr;
 rewrite (N.add_comm off),!deep_stack_word_frame by (clear - OFF;lia);
 unfold strncpy_entry,strncpy_m3,strncpy_m2,strncpy_m1;
 rewrite !deep_stack_word_frame by (clear - OFF;lia);reflexivity.
Qed.
Lemma strncpy_result_outer:forall s0 h k di m off,strncpy_pre s0 ->off<=12 ->strncpy_result s0 h k di m ->
 getmem 32 LittleE 4 m (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 h k di m off PRE OFF (_ & _ & FRAME). rewrite FRAME;[apply strncpy_seed_outer;exact OFF|].
 apply noverlap_symmetry. eapply noverlap_shrink;[|exact (proj1 (proj2 (proj2 PRE)))].
 rewrite (N.add_comm off),msub_msub_distr,add_msub_l,mp2_add_l.
 rewrite N.mod_small by (clear - OFF;lia). clear - OFF;lia.
Qed.
