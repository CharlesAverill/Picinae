Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_bits.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal32 i386_decimal_tests atoi_i386 atoi_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma atoi_entry_segment:forall s0 t1,
 nextinv atoi_i386 (atoi_invs s0) atoi_exit false ((Addr 0x3ec80,s0)::t1).
Proof. intros;repeat x86_step;unfold decimal32_frame,save_ebx_memory;psimpl;repeat split;reflexivity. Qed.
Lemma atoi_setup_segment:forall s0 s t1,decimal32_frame s0 s ->
 nextinv atoi_i386 (atoi_invs s0) atoi_exit false ((Addr 0x3ec81,s)::t1).
Proof.
 intros s0 s t1 (MEM & SP & SI & DI & BP & RD & WR).
 pose proof (getmem_bound 32 LittleE 4 (s0 V_MEM32) (4+s0 R_ESP)) as PBOUND.
 repeat x86_step. unfold decimal32_spaces,decimal32_frame;psimpl.
 rewrite save_ebx_stack_word by lia.
 split;[repeat split;first[reflexivity|assumption]|].
 exists 0. unfold decimal_spaces,nonzero_prefix,cdecl_arg;psimpl.
 try rewrite (N.mod_small _ _ PBOUND). repeat split;try reflexivity.
 all: try (intros i I;exact (False_ind _ (N.nlt_0_r i I))).
 all: symmetry;apply N.mod_small;exact PBOUND.
Qed.
Lemma atoi_spaces_segment:forall s0 s (PRE0:decimal32_pre s0) t1,decimal32_spaces s0 s ->
 nextinv atoi_i386 (atoi_invs s0) atoi_exit false ((Addr 0x3ec93,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(MEM & SP & SI & DI & BP & RD & WR) [w [SPACES [PREFIX DX]]]].
 pose proof (decimal32_read s0 w PRE0 PREFIX) as READ.
 pose proof (getmem_bound 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)) as BYTEBOUND.
 repeat x86_step.
 all: unfold decimal32_spaces,decimal32_sign,decimal32_frame;psimpl;elimstore;psimpl;
   try rewrite !getmem_mod_l in *;rewrite READ in *.
 all: rewrite decimal_space_range_flag in BC by exact BYTEBOUND;
   try rewrite decimal_flag_zero in BC;try rewrite decimal_flag_nonzero in BC;
   try rewrite decimal_sign_low_byte in BC0 by exact BYTEBOUND;csimpl.
 - assert (SPACE:decimal_space (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w))) by (left;exact BC0).
   split;[repeat split;first[reflexivity|assumption]|]. exists (w+1). split.
   + apply decimal_spaces_succ;assumption.
   + split.
     * apply prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;apply decimal_space_nonzero;exact SPACE].
     * f_equal;clear;lia.
 - split;[repeat split;first[reflexivity|assumption]|]. exists w.
   split;[exact SPACES|]. split;[exact PREFIX|]. split.
   + unfold decimal_space;intros [EQ|RANGE];[contradiction|].
     assert (YES:(9<=?getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w))&&
      (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)<=?13)=true).
     { apply andb_true_iff;split;apply N.leb_le;clear - RANGE;lia. }
     congruence.
   + split;reflexivity.
 - assert (YES:(9<=?getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w))&&
      (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)<=?13)=true).
   { destruct ((9<=?getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w))&&
      (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)<=?13));[reflexivity|discriminate]. }
   apply andb_true_iff in YES;csimpl.
   assert (SPACE:decimal_space (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w))) by (right;exact YES).
   split;[repeat split;first[reflexivity|assumption]|]. exists (w+1). split.
   + apply decimal_spaces_succ;assumption.
   + split.
     * apply prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;apply decimal_space_nonzero;exact SPACE].
     * f_equal;clear;lia.
Qed.
