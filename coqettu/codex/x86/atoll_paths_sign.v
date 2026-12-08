Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_bits.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal32 i386_decimal64 i386_decimal_tests atoll_i386 atoll_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma atoll_sign_segment:forall s0 s t1,decimal64_sign s0 s ->
 nextinv atoll_i386 (atoll_invs s0) atoll_exit false ((Addr 0x30da5,s)::t1).
Proof.
 intros s0 s t1 [(MEM & SP & RD & WR) [w (SPACES & PREFIX & NOSPACE & DX & CX)]].
 pose proof (getmem_bound 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)) as BYTEBOUND.
 repeat x86_step.
 all: unfold decimal64_start,decimal64_frame;psimpl;elimstore;psimpl;
   try rewrite !getmem_mod_l in *;try rewrite decimal_sign_low_byte in * by exact BYTEBOUND;csimpl.
 - assert (SIGN:decimal_sign (s0 V_MEM32) (cdecl_arg s0) w 1 false).
   { right;left;repeat split;first[reflexivity|assumption]. }
   split;[repeat split;first[reflexivity|assumption]|]. exists w,1,false.
   split;[exact (conj SPACES (conj NOSPACE SIGN))|]. split.
   + eapply decimal_sign_nonzero_prefix;[exact PREFIX|exact SIGN].
   + split;[f_equal;clear;lia|reflexivity].
 - assert (SIGN:decimal_sign (s0 V_MEM32) (cdecl_arg s0) w 1 true).
   { right;right;repeat split;first[reflexivity|assumption]. }
   split;[repeat split;first[reflexivity|assumption]|]. exists w,1,true.
   split;[exact (conj SPACES (conj NOSPACE SIGN))|]. split.
   + eapply decimal_sign_nonzero_prefix;[exact PREFIX|exact SIGN].
   + split;[f_equal;clear;lia|reflexivity].
 - assert (SIGN:decimal_sign (s0 V_MEM32) (cdecl_arg s0) w 0 false).
   { left;repeat split;first[reflexivity|assumption]. }
   split;[repeat split;first[reflexivity|assumption]|]. exists w,0,false.
   split;[exact (conj SPACES (conj NOSPACE SIGN))|]. split.
   + eapply decimal_sign_nonzero_prefix;[exact PREFIX|exact SIGN].
   + split;[rewrite N.add_0_r;exact DX|reflexivity].
Qed.
