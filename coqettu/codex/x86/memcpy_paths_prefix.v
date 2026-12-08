Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_byte_copy.
From Picinae.coqettu.codex.x86 Require Import i386_memory_copy i386_memory_copy_arith memcpy_i386 memcpy_support memcpy_paths_words.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma memcpy_prefix_mask:forall p,N.land p 3=p mod 4.
Proof. intro p;change 3 with (N.ones 2);rewrite N.land_ones;reflexivity. Qed.
Lemma memcpy_prefix_mask_pointer:forall p,N.land (p mod 2^32) 3=p mod 4.
Proof. intro p;rewrite memcpy_prefix_mask;change 4 with (2^2);rewrite mp2_mod_mod_min;reflexivity. Qed.
Lemma memcpy_prefix_positive:forall p n,4<=n ->p mod 4<>0 ->0<memory_copy_prefix_count p n.
Proof.
 intros p n N NZ;unfold memory_copy_prefix_count;rewrite (proj2 (N.ltb_ge n 4) N).
 pose proof (N.mod_lt p 4 ltac:(discriminate)) as R;rewrite N.mod_small by lia;lia.
Qed.
Lemma memcpy_branch_segment:forall s0 s t1,memcpy_setup s0 s ->
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75dbd,s)::t1).
Proof.
 intros s0 s t1 [(MEM & SP & BX & BP & AX & RD & WR & DF) [(DI & SI) CX]].
 pose proof (memory_copy_count_bound s0) as NB.
 assert (PB:cdecl_arg s0<2^32) by (unfold cdecl_arg;apply getmem_bound).
 assert (QB:binary_arg2 s0<2^32) by (unfold binary_arg2;apply getmem_bound).
 rewrite N.add_0_r,(N.mod_small _ _ PB) in DI;rewrite N.add_0_r,(N.mod_small _ _ QB) in SI.
 x86_step;try rewrite (N.mod_small _ _ NB).
 destruct (memory_copy_count s0<?4) eqn:SHORT.
 - assert (PREFIX:memcpy_prefix s0=0) by (apply memory_copy_prefix_short;apply N.ltb_lt;exact SHORT).
   x86_step;unfold memcpy_word_setup,memory_copy_frame,memcpy_cursors;psimpl.
   rewrite PREFIX,!N.add_0_r,N.sub_0_r;try rewrite (N.mod_small _ _ PB),(N.mod_small _ _ QB);split;[repeat split;first[assumption|reflexivity]|].
   split;[split;first[assumption|reflexivity]|reflexivity].
 - apply N.ltb_ge in SHORT.
   do 2 x86_step;try rewrite memcpy_prefix_mask_pointer;try rewrite memcpy_prefix_mask.
   destruct (N.eq_dec (cdecl_arg s0 mod 4) 0) as [ALIGNED|UNALIGNED].
   + assert (PREFIX:memcpy_prefix s0=0) by (apply memory_copy_prefix_aligned;exact ALIGNED).
     rewrite ALIGNED;x86_step;unfold memcpy_word_setup,memory_copy_frame,memcpy_cursors;psimpl.
     rewrite PREFIX,!N.add_0_r,N.sub_0_r;try rewrite (N.mod_small _ _ PB),(N.mod_small _ _ QB);split;[repeat split;first[assumption|reflexivity]|].
     split;[split;first[assumption|reflexivity]|reflexivity].
   + assert (TEST:(cdecl_arg s0 mod 4=?0)=false) by (apply N.eqb_neq;exact UNALIGNED).
     rewrite TEST;x86_step;unfold memcpy_bytes,memory_copy_frame,memcpy_cursors;psimpl.
     exists 0;split;[apply memcpy_prefix_positive;assumption|]. rewrite !N.add_0_r,N.sub_0_r.
     rewrite (N.mod_small _ _ PB),(N.mod_small _ _ QB).
     split;[repeat split;first[assumption|reflexivity]|]. split;[split;first[assumption|reflexivity]|reflexivity].
Qed.
Lemma memcpy_prefix_segment:forall s0 s (PRE0:memory_copy_pre s0) t1,memcpy_bytes s0 s ->
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75dca,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & K & (MEM & SP & BX & BP & AX & RD & WR & DF) & (DI & SI) & CX).
 pose proof (proj2 (memcpy_prefix_bound s0)) as PFIT.
 assert (KN:k<memory_copy_count s0) by (clear - K PFIT;lia).
 assert (FIT:k+1<=memory_copy_count s0) by (clear - KN;lia).
 assert (N:4<=memory_copy_count s0).
 { destruct (N.lt_ge_cases (memory_copy_count s0) 4) as [SHORT|LONG];[|exact LONG].
   pose proof (memory_copy_prefix_short (cdecl_arg s0) (memory_copy_count s0) SHORT) as ZERO.
   change (memcpy_prefix s0=0) in ZERO;rewrite ZERO in K;exfalso;clear - K;lia. }
 pose proof (memory_copy_source_read s0 k 1 PRE0 FIT) as READ.
 pose proof (memcpy_counter_decrement (memory_copy_count s0) k KN (memory_copy_count_bound s0)) as DEC.
 assert (AP:k+1<=memcpy_prefix s0) by (clear - K;lia).
 pose proof (memory_copy_prefix_alignment (cdecl_arg s0) (memory_copy_count s0) (k+1) N AP) as ALIGN.
 do 3 x86_step;try rewrite !getmem_mod_l;rewrite READ,memory_copy_step1,DEC.
 try rewrite memcpy_prefix_mask_pointer;try rewrite memcpy_prefix_mask.
 replace (1+cdecl_arg s0+k) with (cdecl_arg s0+(k+1)) by (generalize (cdecl_arg s0);clear;intros;lia).
 replace (1+binary_arg2 s0+k) with (binary_arg2 s0+(k+1)) by (generalize (binary_arg2 s0);clear;intros;lia).
 destruct (N.eq_dec (k+1) (memcpy_prefix s0)) as [LAST|MORE].
 - assert (TEST:((cdecl_arg s0+(k+1)) mod 4=?0)=true) by (apply N.eqb_eq;apply ALIGN;exact LAST).
   rewrite TEST;x86_step;unfold memcpy_word_setup,memory_copy_frame,memcpy_cursors;psimpl.
   split.
   + split;[rewrite LAST;reflexivity|]. repeat split;first[assumption|reflexivity].
   + split.
     * split.
       -- rewrite <-LAST;generalize (cdecl_arg s0);clear;intros;f_equal;lia.
       -- rewrite <-LAST;generalize (binary_arg2 s0);clear;intros;f_equal;lia.
     * rewrite <-LAST;generalize (memory_copy_count s0);clear;intro count;lia.
 - assert (NEXT:k+1<memcpy_prefix s0) by (clear - K MORE;lia).
   assert (TEST:((cdecl_arg s0+(k+1)) mod 4=?0)=false).
   { apply N.eqb_neq;intro ZERO;apply MORE;apply ALIGN;exact ZERO. }
   rewrite TEST;x86_step;unfold memcpy_bytes,memory_copy_frame,memcpy_cursors;psimpl.
   exists (k+1);split;[exact NEXT|]. split;[repeat split;first[assumption|reflexivity]|]. split.
   + split.
     * generalize (cdecl_arg s0);clear;intros;f_equal;lia.
     * generalize (binary_arg2 s0);clear;intros;f_equal;lia.
   + generalize (memory_copy_count s0);clear;intro count;lia.
Qed.
