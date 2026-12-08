Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_strings i386_memory i386_calls.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack getenv_initial getenv_i386 getenv_linked getenv_invariants.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma getenv_dispatch_segment:forall s0 s (PRE0:getenv_pre s0) t1,getenv_after_search s0 s ->
 nextinv getenv_linked (getenv_invs s0) getenv_exit false ((Addr 0x501f5,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(MF & SAVED & SP & RD & WR) (DI & BX & n & STOP & AX)].
 pose proof (environment_name_stop_bound _ _ _ STOP) as NB.
 pose proof (environment_name_byte_avoids s0 n PRE0 (proj1 STOP)) as NO.
 pose proof (environment_frame_read s0 (s V_MEM32) (cdecl_arg s0+n) 1 MF NO) as READ.
 pose proof (environment_globals_read s0 (s V_MEM32) PRE0 MF) as [GOT GLOBAL].
 do 3 x86_step.
 destruct (N.eq_dec n 0) as [ZERO|NONZERO].
 - subst n;x86_step;unfold getenv_null,environment_caller_frame;psimpl.
   split.
   + split;[exact MF|]. split;[exact SAVED|]. repeat split;first[reflexivity|assumption].
   + left;exists 0;split;[exact STOP|]. split;[left;reflexivity|reflexivity].
 - assert (NZ:(n=?0)=false) by (apply N.eqb_neq;exact NONZERO).
   rewrite NZ;do 2 x86_step.
   try rewrite !getmem_mod_l;rewrite READ.
   destruct (proj2 (proj2 STOP)) as [NAMEZERO|NAMEEQ].
   + rewrite NAMEZERO;do 2 x86_step.
     unfold getenv_got;replace (60+741276) with environment_got_cell by reflexivity.
     rewrite GOT;x86_step;rewrite GLOBAL.
     assert (VALID:environment_name (s0 V_MEM32) (cdecl_arg s0) n) by
      (apply environment_name_valid;assumption).
     destruct (N.eq_dec (environment_vector s0) 0) as [VZERO|VN].
     * rewrite VZERO;do 2 x86_step;unfold getenv_null,environment_caller_frame;psimpl.
       split.
       -- split;[exact MF|]. split;[exact SAVED|]. repeat split;first[reflexivity|assumption].
       -- right;exists n;split;[exact VALID|]. left;split;[exact VZERO|reflexivity].
     * x86_step.
       assert (VNZ:(environment_vector s0=?0)=false) by (apply N.eqb_neq;exact VN).
       rewrite VNZ;x86_step;unfold getenv_loop,environment_caller_frame;psimpl.
       split.
       -- split;[exact MF|]. split;[exact SAVED|]. repeat split;first[reflexivity|assumption].
       -- split;[reflexivity|]. split;[reflexivity|]. exists n,0. split.
          ++ unfold getenv_loop_data;split;[exact VALID|]. split;[exact VN|].
             split;intros i I;exfalso;clear - I;lia.
          ++ split;[reflexivity|]. rewrite N.mul_0_r,N.add_0_r.
             symmetry;apply N.mod_small;unfold environment_vector;apply getmem_bound.
   + rewrite NAMEEQ;x86_step;unfold getenv_null,environment_caller_frame;psimpl.
     split.
     * split;[exact MF|]. split;[exact SAVED|]. repeat split;first[reflexivity|assumption].
     * left;exists n;split;[exact STOP|]. split;[right;exact NAMEEQ|reflexivity].
Qed.
