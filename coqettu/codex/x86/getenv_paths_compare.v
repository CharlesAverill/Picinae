Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_strings i386_bounded_stringcmp i386_calls.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack i386_environment_compare getenv_initial getenv_i386 getenv_linked getenv_invariants.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma environment_comparison_bound:forall m p q n v,bounded_byte_string_result m p q n v ->v<2^32.
Proof.
 intros m p q n v [(ZERO & VALUE)|(k & K & PREFIX & STOP & VALUE)];rewrite VALUE;[clear;lia|apply msub_lt].
Qed.
Lemma getenv_loop_reject:forall s0 n j,getenv_loop_data s0 n j ->environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->
 ~environment_match (s0 V_MEM32) (cdecl_arg s0) n (environment_entry (s0 V_MEM32) (environment_vector s0) j) ->
 getenv_loop_data s0 n (j+1).
Proof.
 intros s0 n j (NAME & NV & TABLE & MISSES) NZ MISS;unfold getenv_loop_data.
 split;[exact NAME|]. split;[exact NV|]. split.
 - apply environment_vector_advance;assumption.
 - apply environment_misses_advance;assumption.
Qed.
Lemma getenv_comparison_segment:forall s0 s (PRE0:getenv_pre s0) t1,getenv_compare_after s0 s ->
 nextinv getenv_linked (getenv_invs s0) getenv_exit false ((Addr 0x5022d,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(MF & SAVED & SP & RD & WR) (DI & BX & n & j & DATA & QNZ & BP & SI & RESULT)].
 pose proof (environment_comparison_bound _ _ _ _ _ RESULT) as AXB.
 destruct DATA as (NAME & NV & TABLE & MISSES).
 pose proof (proj1 (proj2 (proj1 (proj2 NAME)))) as NAMENZ.
 pose proof (environment_compare_zero _ _ _ _ _ NAMENZ RESULT) as ZEROIFF.
 assert (SAFE:environment_input_avoids s0 (environment_vector s0+4*j) 4).
 { destruct PRE0 as (_ & _ & _ & _ & T & _);apply T;assumption. }
 pose proof (environment_frame_read s0 (s V_MEM32) (environment_vector s0+4*j) 4 MF SAFE) as READENTRY.
 fold (environment_entry (s0 V_MEM32) (environment_vector s0) j) in READENTRY.
 do 2 x86_step;try rewrite (N.mod_small (s R_EAX) (2^32) AXB).
 destruct (N.eq_dec (s R_EAX) 0) as [ZERO|NONZERO].
 - rewrite ZERO;do 2 x86_step;try rewrite getmem_mod_l;rewrite READENTRY.
   assert (SAME:forall i,i<n ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+i)=
    getmem 32 LittleE 1 (s0 V_MEM32) (environment_entry (s0 V_MEM32) (environment_vector s0) j+i)) by (apply ZEROIFF;exact ZERO).
   assert (ENVNZ:nonzero_prefix (s0 V_MEM32) (environment_entry (s0 V_MEM32) (environment_vector s0) j) n).
   { intros i I;rewrite <-(SAME i I);apply NAMENZ;exact I. }
   pose proof (environment_value_original_read s0 (s V_MEM32) j n PRE0 MF NV TABLE QNZ ENVNZ) as READEND.
   x86_step;try rewrite getmem_mod_l;rewrite READEND.
   pose proof (getmem_bound 32 LittleE 1 (s0 V_MEM32)
    (environment_entry (s0 V_MEM32) (environment_vector s0) j+n)) as BYTEBOUND.
   rewrite !(N.mod_small _ (2^8) BYTEBOUND).
   try replace (61 mod 2^8) with 61 by reflexivity.
   destruct (N.eq_dec (getmem 32 LittleE 1 (s0 V_MEM32)
    (environment_entry (s0 V_MEM32) (environment_vector s0) j+n)) 61) as [MATCH|DIFFERENT].
   + rewrite MATCH. do 3 x86_step.
     unfold getenv_restoring,environment_caller_frame. psimpl.
     split;[split;[exact MF|];split;[exact SAVED|];repeat split;first[assumption|reflexivity]|].
     right;exists n;split;[exact NAME|]. right;exists j.
     split;[exact NV|]. split;[exact TABLE|]. split;[exact MISSES|]. right.
     split;[exact QNZ|]. split.
     * split;[exact SAME|exact MATCH].
     * generalize (environment_entry (s0 V_MEM32) (environment_vector s0) j);clear;intro entry;f_equal;lia.
   + assert (NE:(getmem 32 LittleE 1 (s0 V_MEM32)
      (environment_entry (s0 V_MEM32) (environment_vector s0) j+n)=?61)=false) by (apply N.eqb_neq;exact DIFFERENT).
     rewrite NE;x86_step;unfold getenv_advance,environment_caller_frame;psimpl.
     split;[split;[exact MF|];split;[exact SAVED|];repeat split;first[assumption|reflexivity]|].
     split;[first[assumption|reflexivity]|]. split;[first[assumption|reflexivity]|]. exists n,j;split.
     * apply getenv_loop_reject;[exact (conj NAME (conj NV (conj TABLE MISSES)))|exact QNZ|].
       intro BAD;apply DIFFERENT;exact (proj2 BAD).
     * split;reflexivity.
 - assert (NZ:(s R_EAX=?0)=false) by (apply N.eqb_neq;exact NONZERO).
   rewrite NZ;x86_step;unfold getenv_advance,environment_caller_frame;psimpl.
   split;[split;[exact MF|];split;[exact SAVED|];repeat split;first[assumption|reflexivity]|].
   split;[first[assumption|reflexivity]|]. split;[first[assumption|reflexivity]|]. exists n,j;split.
   + apply getenv_loop_reject;[exact (conj NAME (conj NV (conj TABLE MISSES)))|exact QNZ|].
     intro MATCH;apply NONZERO;apply ZEROIFF;exact (proj1 MATCH).
   + split;[exact BP|exact SI].
Qed.
