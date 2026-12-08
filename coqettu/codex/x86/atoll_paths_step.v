Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_bits i386_abs64.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal32 i386_decimal64 i386_decimal_pair i386_decimal_pair_step i386_decimal_raw_step i386_decimal_tests atoll_i386 atoll_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma decimal_digit_sign_mask:forall c,decimal_digit c ->ashiftr 32 (c-48) 31=0.
Proof.
 intros c [LO HI];rewrite ashiftr31_mask by lia.
 rewrite (proj2 (N.ltb_lt (c-48) (2^31)) ltac:(lia));reflexivity.
Qed.
Lemma atoll_digit_step_segment:forall s0 s t1,decimal64_consume s0 s ->
 nextinv atoll_i386 (atoll_invs s0) atoll_exit false ((Addr 0x30dc0,s)::t1).
Proof.
 intros s0 s t1 (w & step & neg & k & ((MEM & SP & RD & WR) & HEADER & DIGITS & PREFIX & DX & BP & ACC) & DIGIT & AX).
 repeat x86_step;unfold decimal64_head,decimal64_loop,decimal64_frame;psimpl.
 exists w,step,neg,(k+1). split;[repeat split;first[reflexivity|assumption]|]. split;[exact HEADER|]. split.
 - apply decimal_digits_succ;assumption.
 - split.
   + replace (w+step+(k+1)) with (w+step+k+1) by (clear;lia).
     apply prefix_advance1;[exact PREFIX|]. rewrite getmem_mod_l.
     replace (cdecl_arg s0+(w+step+k)) with (cdecl_arg s0+(w+step)+k) by (clear;lia).
     apply decimal_digit_nonzero;exact DIGIT.
   + split;[f_equal;clear;lia|]. split;[first[reflexivity|assumption]|].
     rewrite decimal_value_succ.
     replace (cdecl_arg s0+w+step+k) with (cdecl_arg s0+(w+step)+k) by (clear;lia).
     set (l:=s R_ESI) in *;set (h:=s R_EDI) in *.
     set (d:=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k)-48) in *.
     replace (l+N.shiftl l 2+l+N.shiftl l 2) with (decimal_raw_five l+decimal_raw_five l) by (unfold decimal_raw_five;clear;lia).
     change (decimal64_accum
      (msub 32 (decimal_raw_five l+decimal_raw_five l) d)
      (msub 32 (msub 32 (decimal_raw_ten_hi l h) (ashiftr 32 d (N.land 31 31)))
       (if (decimal_raw_five l+decimal_raw_five l) mod 2^32<?d then 1 else 0))
      (10*decimal_value (s0 V_MEM32) (cdecl_arg s0) (w+step) k+d)).
     assert (MASK:ashiftr 32 d (N.land 31 31)=0).
     { change (ashiftr 32 d 31=0);unfold d;apply decimal_digit_sign_mask;exact DIGIT. }
     rewrite MASK,msub_0_r,msub_mod_l,decimal_step_lo_raw,decimal_step_hi_raw by lia.
     unfold decimal64_accum in *;destruct ACC as (L & H & PAIR).
     split;[unfold decimal_step_lo;apply msub_lt|]. split;[unfold decimal_step_hi;apply msub_lt|].
     rewrite decimal_step_value by (first[exact L|unfold d;destruct DIGIT;lia]).
     rewrite PAIR,decimal_negative_step;reflexivity.
Qed.
