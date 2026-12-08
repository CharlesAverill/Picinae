Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_strings i386_calls.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack getenv_initial getenv_compare_setup getenv_i386 getenv_linked getenv_invariants.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma getenv_advance_segment:forall s0 s t1,getenv_advance s0 s ->
 nextinv getenv_linked (getenv_invs s0) getenv_exit false ((Addr 0x50219,s)::t1).
Proof.
 intros s0 s t1 [(MF & SAVED & SP & RD & WR) (DI & BX & n & j & DATA & BP & SI)].
 x86_step;unfold environment_caller_frame;simpl_stores.
 split;[split;[exact MF|];split;[exact SAVED|];repeat split;first[reflexivity|assumption]|].
 split;[first[reflexivity|assumption]|]. split;[first[reflexivity|assumption]|]. exists n,(j+1);split;[exact DATA|]. split;[first[reflexivity|assumption]|].
 generalize (environment_vector s0);clear;intro vector;f_equal;lia.
Qed.
Lemma getenv_loop_segment:forall s0 s (PRE0:getenv_pre s0) t1,getenv_loop s0 s ->
 nextinv getenv_linked (getenv_invs s0) getenv_exit false ((Addr 0x5021c,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(MF & SAVED & SP & RD & WR) (DI & BX & n & j & DATA & BP & SI)].
 destruct DATA as (NAME & NV & TABLE & MISSES).
 assert (SAFE:environment_input_avoids s0 (environment_vector s0+4*j) 4).
 { destruct PRE0 as (_ & _ & _ & _ & T & _);apply T;assumption. }
 pose proof (environment_frame_read s0 (s V_MEM32) (environment_vector s0+4*j) 4 MF SAFE) as READ.
 fold (environment_entry (s0 V_MEM32) (environment_vector s0) j) in READ.
 x86_step;try rewrite getmem_mod_l;rewrite READ.
 destruct (N.eq_dec (environment_entry (s0 V_MEM32) (environment_vector s0) j) 0) as [ZERO|NZ].
 - rewrite ZERO;do 2 x86_step;unfold getenv_null,environment_caller_frame;psimpl.
   split.
   + split;[exact MF|]. split;[exact SAVED|]. repeat split;first[reflexivity|assumption].
   + right;exists n;split;[exact NAME|]. right;exists j.
     split;[exact NV|]. split;[exact TABLE|]. split;[exact MISSES|]. left;split;[exact ZERO|reflexivity].
 - x86_step.
   assert (NZB:(environment_entry (s0 V_MEM32) (environment_vector s0) j=?0)=false) by (apply N.eqb_neq;exact NZ).
   rewrite NZB;x86_step;do 4 x86_step.
   unfold getenv_compare_before,getenv_exact_frame;psimpl.
   exists (s V_MEM32),n,j;split;[exact MF|]. split;[exact SAVED|].
   split;[exact (conj NAME (conj NV (conj TABLE MISSES)))|]. split;[exact NZ|].
   unfold getenv_compare_m3,getenv_compare_m2,getenv_compare_m1;repeat split;first[reflexivity|assumption].
Qed.
