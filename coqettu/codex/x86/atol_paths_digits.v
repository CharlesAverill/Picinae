Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_bits.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal32 i386_decimal_tests atol_i386 atol_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma atol_start_segment:forall s0 s t1,decimal32_start s0 s ->
 nextinv atol_i386 (atol_invs s0) atol_exit false ((Addr 0x3ed19,s)::t1).
Proof.
 intros s0 s t1 [(MEM & SP & SI & DI & BP & RD & WR) (w & step & neg & HEADER & PREFIX & DX & BX)].
 repeat x86_step;unfold decimal32_head,decimal32_loop,decimal32_frame;psimpl.
 exists w,step,neg,0. split;[repeat split;first[reflexivity|assumption]|]. split;[exact HEADER|]. split.
 - intros i I;exfalso;exact (N.nlt_0_r i I).
 - rewrite !N.add_0_r. split;[exact PREFIX|]. repeat split;first[reflexivity|assumption].
Qed.
Lemma atol_digit_load_segment:forall s0 s (PRE0:decimal32_pre s0) t1,decimal32_head s0 s ->
 nextinv atol_i386 (atol_invs s0) atol_exit false ((Addr 0x3ed2a,s)::t1).
Proof.
 intros s0 s PRE0 t1 (w & step & neg & k & (MEM & SP & SI & DI & BP & RD & WR) & HEADER & DIGITS & PREFIX & DX & BX & AX).
 pose proof (decimal32_read s0 (w+step+k) PRE0 PREFIX) as READ.
 replace (cdecl_arg s0+(w+step+k)) with (cdecl_arg s0+(w+step)+k) in READ by (clear;lia).
 pose proof (getmem_bound 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k)) as BYTEBOUND.
 repeat x86_step.
 all: unfold decimal32_finish,decimal32_consume,decimal32_loop,decimal32_frame;psimpl;elimstore;psimpl;
  try rewrite !getmem_mod_l in *;rewrite READ in *.
 all: rewrite decimal_digit_range_flag in BC by exact BYTEBOUND;try rewrite decimal_flag_zero in BC;csimpl.
 - assert (STOP:~decimal_digit (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k))).
   { unfold decimal_digit;intro RANGE.
     assert (YES:(48<=?getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k))&&
      (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k)<=?57)=true).
     { apply andb_true_iff;split;apply N.leb_le;clear - RANGE;lia. } congruence. }
   split;[repeat split;first[reflexivity|assumption]|]. exists w,step,neg,k. split.
   + destruct HEADER as (SPACES & NOSPACE & SIGN);exact (conj SPACES (conj NOSPACE (conj SIGN (conj DIGITS STOP)))).
   + split;first[reflexivity|assumption].
 - assert (YES:(48<=?getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k))&&
      (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k)<=?57)=true).
   { destruct ((48<=?getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k))&&
      (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k)<=?57));[reflexivity|discriminate]. }
   apply andb_true_iff in YES;csimpl.
   exists w,step,neg,k. split.
   + split;[repeat split;first[reflexivity|assumption]|]. split;[exact HEADER|].
     split;[exact DIGITS|]. split;[exact PREFIX|]. split;[f_equal;clear;lia|].
     split;first[reflexivity|assumption].
   + split;[exact YES|]. rewrite decimal_digit_word by assumption;reflexivity.
Qed.
Definition atol_accumulator (x v:N):=x=msub 32 0 v.
Lemma atol_digit_step_segment:forall s0 s t1,decimal32_consume s0 s ->
 nextinv atol_i386 (atol_invs s0) atol_exit false ((Addr 0x3ed20,s)::t1).
Proof.
 intros s0 s t1 (w & step & neg & k & ((MEM & SP & SI & DI & BP & RD & WR) & HEADER & DIGITS & PREFIX & DX & BX & AX) & DIGIT & CX).
 change (atol_accumulator (s R_EAX) (decimal_value (s0 V_MEM32) (cdecl_arg s0) (w+step) k)) in AX.
 repeat x86_step;unfold decimal32_head,decimal32_loop,decimal32_frame;psimpl.
 exists w,step,neg,(k+1). split;[repeat split;first[reflexivity|assumption]|]. split;[exact HEADER|]. split.
 - apply decimal_digits_succ;assumption.
 - split.
   + replace (w+step+(k+1)) with (w+step+k+1) by (clear;lia).
     apply prefix_advance1;[exact PREFIX|]. rewrite getmem_mod_l.
     replace (cdecl_arg s0+(w+step+k)) with (cdecl_arg s0+(w+step)+k) by (clear;lia).
     apply decimal_digit_nonzero;exact DIGIT.
   + split;[f_equal;clear;lia|]. split;[first[reflexivity|assumption]|].
     rewrite decimal_value_succ.
     unfold atol_accumulator in AX.
     replace (cdecl_arg s0+w+step+k) with (cdecl_arg s0+(w+step)+k) by (clear;lia).
     replace (s R_EAX+s R_EAX*4+s R_EAX+s R_EAX*4) with (10*s R_EAX) by (clear;lia).
     rewrite AX,decimal_negative_step;reflexivity.
Qed.
