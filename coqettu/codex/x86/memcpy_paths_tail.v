Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_byte_copy.
From Picinae.coqettu.codex.x86 Require Import i386_memory_copy i386_memory_copy_arith memcpy_i386 memcpy_support memcpy_paths_words.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma memcpy_mask_three:forall n,N.land n 3=n mod 4.
Proof. intro n;change 3 with (N.ones 2);rewrite N.land_ones;reflexivity. Qed.
Lemma memcpy_tail_setup_segment:forall s0 s t1,memcpy_tail_setup s0 s ->
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75ddb,s)::t1).
Proof.
 intros s0 s t1 [(MEM & SP & BX & BP & AX & RD & WR & DF) [(DI & SI) (CX & DX)]].
 pose proof (memcpy_count_decomposition s0) as [DECOMP TBOUND].
 x86_step;rewrite memcpy_mask_three.
 fold (memcpy_tail s0).
 destruct (N.eq_dec (memcpy_tail s0) 0) as [ZERO|NZ].
 - rewrite ZERO;x86_step;unfold memory_copy_frame;psimpl.
   assert (END:memcpy_prefix s0+4*memcpy_words s0=memory_copy_count s0).
   { rewrite ZERO,N.add_0_r in DECOMP;exact DECOMP. }
   rewrite <-END;repeat split;first[assumption|reflexivity].
 - assert (TEST:(memcpy_tail s0=?0)=false) by (apply N.eqb_neq;exact NZ).
   rewrite TEST;x86_step;unfold memcpy_tail_loop,memory_copy_frame,memcpy_cursors;psimpl.
   exists (memcpy_prefix s0+4*memcpy_words s0);split;[clear;lia|].
   split;[set (prefix:=memcpy_prefix s0) in *;set (words:=memcpy_words s0) in *;set (tail:=memcpy_tail s0) in *;set (count:=memory_copy_count s0) in *;clearbody prefix words tail count;clear - DECOMP NZ;lia|].
   split;[repeat split;first[assumption|reflexivity]|]. split;[split;first[assumption|reflexivity]|].
   split;[first[assumption|reflexivity]|].
   set (prefix:=memcpy_prefix s0) in *;set (words:=memcpy_words s0) in *;set (tail:=memcpy_tail s0) in *;set (count:=memory_copy_count s0) in *;clearbody prefix words tail count;clear - DECOMP NZ;lia.
Qed.
Lemma memcpy_tail_segment:forall s0 s (PRE0:memory_copy_pre s0) t1,memcpy_tail_loop s0 s ->
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75de0,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & LOW & K & (MEM & SP & BX & BP & AX & RD & WR & DF) & (DI & SI) & CX & DX).
 assert (FIT:k+1<=memory_copy_count s0) by (clear - K;lia).
 pose proof (memory_copy_source_read s0 k 1 PRE0 FIT) as READ.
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
