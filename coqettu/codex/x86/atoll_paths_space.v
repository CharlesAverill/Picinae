Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_strings i386_bits.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal64 i386_decimal_tests atoll_i386 atoll_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma atoll_entry_segment:forall s0 t1,
 nextinv atoll_i386 (atoll_invs s0) atoll_exit false ((Addr 0x30d80,s0)::t1).
Proof. intros;repeat x86_step;unfold decimal64_frame,save4_registers;psimpl;repeat split;reflexivity. Qed.
Lemma atoll_setup_segment:forall s0 s t1,decimal64_frame s0 s ->
 nextinv atoll_i386 (atoll_invs s0) atoll_exit false ((Addr 0x30d84,s)::t1).
Proof.
 intros s0 s t1 (MEM & SP & RD & WR).
 pose proof (getmem_bound 32 LittleE 4 (s0 V_MEM32) (4+s0 R_ESP)) as PBOUND.
 repeat x86_step. unfold decimal64_spaces,decimal64_frame;psimpl.
 pose proof (save4_stack_word s0 None 4 ltac:(lia)) as WORD.
 unfold save4_memory in WORD;rewrite WORD.
 split;[repeat split;first[reflexivity|assumption]|].
 exists 0. unfold decimal_spaces,nonzero_prefix,cdecl_arg;psimpl.
 try rewrite (N.mod_small _ _ PBOUND). repeat split;try reflexivity.
 all: try (intros i I;exact (False_ind _ (N.nlt_0_r i I))).
 all: symmetry;apply N.mod_small;exact PBOUND.
Qed.
Lemma atoll_spaces_segment:forall s0 s (PRE0:decimal64_pre s0) t1,decimal64_spaces s0 s ->
 nextinv atoll_i386 (atoll_invs s0) atoll_exit false ((Addr 0x30d93,s)::t1).
Proof.
 intros s0 s PRE0 t1 [(MEM & SP & RD & WR) [w [SPACES [PREFIX DX]]]].
 pose proof (decimal64_read s0 w PRE0 PREFIX) as READ.
 pose proof (getmem_bound 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)) as BYTEBOUND.
 repeat x86_step.
 all: unfold decimal64_spaces,decimal64_sign,decimal64_frame;psimpl;elimstore;psimpl;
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
