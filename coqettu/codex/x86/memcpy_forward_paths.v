(* Rechecked machine segments for the actual memcpy code under forward-safe overlap. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_byte_copy i386_memory_copy i386_memory_copy_arith memcpy_i386 memcpy_support memcpy_paths_frame memcpy_paths_words memcpy_paths_prefix memcpy_paths_tail.
From Picinae.coqettu.codex.x86 Require Import i386_forward_copy.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma memcpy_forward_entry_segment:forall s0 (PRE0:forward_copy_pre s0) t1,
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75dad,s0)::t1).
Proof.
 intros s0 PRE0 t1;pose proof (proj1 (proj2 PRE0)) as DF.
 do 2 x86_step;unfold memcpy_saved,save_si_di_memory;psimpl;repeat split;first[assumption|reflexivity].
Qed.
Lemma memcpy_forward_restore_segment:forall s0 s (PRE0:forward_copy_pre s0) t1,memory_copy_frame s0 (memory_copy_count s0) s ->
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75de4,s)::t1).
Proof.
 intros s0 s PRE0 t1 (MEM & SP & BX & BP & AX & RD & WR & DF).
 pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
 pose proof (proj1 PRE0 R_ESI 32 eq_refl) as SIB.
 pose proof (proj1 PRE0 R_EDI 32 eq_refl) as DIB.
 pose proof (forward_copy_saved_slot s0 (memory_copy_count s0) 8 PRE0 ltac:(clear;lia) ltac:(clear;lia)) as DI.
 pose proof (forward_copy_saved_slot s0 (memory_copy_count s0) 4 PRE0 ltac:(clear;lia) ltac:(clear;lia)) as SI.
 rewrite (save_si_di_load_di s0 DIB) in DI;rewrite (save_si_di_load_si s0 SIB) in SI.
 do 2 x86_step;unfold memcpy_post,cdecl_leaf_post,cdecl_leaf_frame,memory_copy_reference;psimpl.
 rewrite DI,SI;try rewrite (N.mod_small (s0 R_ESP) (2^32) SPB).
 repeat split;first[assumption|reflexivity].
Qed.
Lemma memcpy_forward_rep_segment:forall s0 s (PRE0:forward_copy_pre s0) t1,memcpy_rep s0 s ->
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75dd9,s)::t1).
Proof.
 intros s0 s PRE0 t1 (j & J & (MEM & SP & BX & BP & AX & RD & WR & DF) & (DI & SI) & CX & DX).
 repeat x86_step.
 destruct (memcpy_words s0-j=?0) eqn:BC in XS;ISA_step_and_simplify XS.
 all: destruct XS as [STORE JUMP];rewrite STORE,JUMP,exitof_some;clear STORE JUMP.
 all: repeat x86_step.
 all: unfold memcpy_rep,memcpy_tail_setup,memory_copy_frame,memcpy_cursors;psimpl.
 all: repeat rewrite setmem_mod_l;csimpl.
 - assert (LAST:j=memcpy_words s0).
   { set (words:=memcpy_words s0) in *;clearbody words;clear - J BC;lia. }
   subst j;split;[repeat split;first[assumption|reflexivity]|].
   split;[split;first[assumption|reflexivity]|]. split;first[assumption|reflexivity].
 - assert (JW:j<memcpy_words s0).
   { set (words:=memcpy_words s0) in *;clearbody words;clear - J BC;lia. }
   assert (FIT:memcpy_prefix s0+4*j+4<=memory_copy_count s0).
   { apply memory_copy_word_fits;[apply memory_copy_prefix_fits|exact JW]. }
   pose proof (forward_copy_source_read s0 (memcpy_prefix s0+4*j) 4 PRE0 FIT) as READ.
   replace (binary_arg2 s0+memcpy_prefix s0+4*j) with (binary_arg2 s0+(memcpy_prefix s0+4*j)) by
    (generalize (binary_arg2 s0),(memcpy_prefix s0);clear;intros;lia).
   replace (cdecl_arg s0+memcpy_prefix s0+4*j) with (cdecl_arg s0+(memcpy_prefix s0+4*j)) by
    (generalize (cdecl_arg s0),(memcpy_prefix s0);clear;intros;lia).
   try rewrite !getmem_mod_l;rewrite READ,memory_copy_step4.
   exists (j+1);split;[set (words:=memcpy_words s0) in *;clearbody words;clear - JW;lia|].
   replace (memcpy_prefix s0+4*(j+1)) with (memcpy_prefix s0+4*j+4) by
    (generalize (memcpy_prefix s0);clear;intro prefix;lia).
   split;[repeat split;first[assumption|reflexivity]|]. split.
   + split.
     * generalize (cdecl_arg s0),(memcpy_prefix s0);clear;intros;f_equal;lia.
     * generalize (binary_arg2 s0),(memcpy_prefix s0);clear;intros;f_equal;lia.
   + split;[apply memcpy_counter_decrement;[exact JW|apply memcpy_word_count_bound]|exact DX].
Qed.
Lemma memcpy_forward_prefix_segment:forall s0 s (PRE0:forward_copy_pre s0) t1,memcpy_bytes s0 s ->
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
 pose proof (forward_copy_source_read s0 k 1 PRE0 FIT) as READ.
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
Lemma memcpy_forward_tail_segment:forall s0 s (PRE0:forward_copy_pre s0) t1,memcpy_tail_loop s0 s ->
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75de0,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & LOW & K & (MEM & SP & BX & BP & AX & RD & WR & DF) & (DI & SI) & CX & DX).
 assert (FIT:k+1<=memory_copy_count s0) by (clear - K;lia).
 pose proof (forward_copy_source_read s0 k 1 PRE0 FIT) as READ.
 pose proof (memcpy_counter_decrement (memory_copy_count s0) k K (memory_copy_count_bound s0)) as DEC.
 do 2 x86_step;try rewrite !getmem_mod_l;rewrite READ,memory_copy_step1.
 rewrite DEC.
 assert (REMB:memory_copy_count s0-k<2^32) by (pose proof (memory_copy_count_bound s0) as NB;clear - NB;lia).
 rewrite (N.mod_small _ _ REMB);try replace (1 mod 2^32) with 1 by reflexivity.
 destruct (N.eq_dec (k+1) (memory_copy_count s0)) as [LAST|MORE].
 - assert (TEST:(memory_copy_count s0-k=?1)=true) by (apply N.eqb_eq;clear - K LAST;lia).
   rewrite TEST;x86_step;unfold memory_copy_frame;psimpl.
   rewrite LAST;repeat split;first[assumption|reflexivity].
 - assert (NEXT:k+1<memory_copy_count s0) by (clear - K MORE;lia).
   assert (TEST:(memory_copy_count s0-k=?1)=false) by (apply N.eqb_neq;clear - K MORE;lia).
   rewrite TEST;x86_step;unfold memcpy_tail_loop,memory_copy_frame,memcpy_cursors;psimpl.
   exists (k+1);split;[clear - LOW;lia|]. split;[exact NEXT|].
   split;[repeat split;first[assumption|reflexivity]|]. split.
   + split.
     * generalize (cdecl_arg s0);clear;intro p;f_equal;lia.
     * generalize (binary_arg2 s0);clear;intro q;f_equal;lia.
   + split;[exact CX|]. generalize (memory_copy_count s0);clear;intro count;lia.
Qed.
