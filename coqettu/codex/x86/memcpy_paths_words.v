Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_byte_copy.
From Picinae.coqettu.codex.x86 Require Import i386_memory_copy i386_memory_copy_arith memcpy_i386 memcpy_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma memcpy_counter_decrement:forall count j,j<count ->count<2^32 ->msub 32 (count-j) 1=count-(j+1).
Proof.
 intros count j J C;rewrite msub_sub by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma memcpy_word_count_bound:forall s0,memcpy_words s0<2^32.
Proof.
 intro s0;pose proof (memory_copy_count_bound s0) as N;pose proof (proj1 (memcpy_count_decomposition s0)) as D.
 clear - N D;lia.
Qed.
Lemma memcpy_word_setup_segment:forall s0 s t1,memcpy_word_setup s0 s ->
 nextinv memcpy_i386 (memcpy_invs s0) memcpy_exit false ((Addr 0x75dd4,s)::t1).
Proof.
 intros s0 s t1 [(MEM & SP & BX & BP & AX & RD & WR & DF) [(DI & SI) CX]].
 do 2 x86_step;unfold memcpy_rep,memory_copy_frame,memcpy_cursors;psimpl.
 exists 0;split;[clear;lia|]. rewrite N.mul_0_r,!N.add_0_r,!N.sub_0_r.
 rewrite N.shiftr_div_pow2.
 split;[repeat split;first[assumption|reflexivity]|]. split.
 - split;first[assumption|reflexivity].
 - unfold memcpy_words;split;reflexivity.
Qed.
Lemma memcpy_rep_segment:forall s0 s (PRE0:memory_copy_pre s0) t1,memcpy_rep s0 s ->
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
   pose proof (memory_copy_source_read s0 (memcpy_prefix s0+4*j) 4 PRE0 FIT) as READ.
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
