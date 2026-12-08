Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_strings i386_binary_call i386_memory_copy i386_bounded_copy i386_byte_copy.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_memory strlcpy_i386 strlcpy_linked strlcpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strlcpy_initial_branch_segment:forall s0 s t1,strlcpy_initial s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x314cf,s)::t1).
Proof.
 intros s0 s t1 [(MEM & SP & DI & RD & WR & DF) [SI DX]].
 pose proof (memory_copy_count_bound s0) as NB.
 assert (PB:cdecl_arg s0<2^32) by (unfold cdecl_arg;apply getmem_bound).
 assert (QB:binary_arg2 s0<2^32) by (unfold binary_arg2;apply getmem_bound).
 repeat x86_step;psimpl;csimpl.
 - exists None,0;split.
   + unfold strlcpy_stop,strlcpy_limit;rewrite BC;split;[clear;lia|]. split;[intros i I;clear - I;lia|left;reflexivity].
   + split;[exact I|].
     assert (ZERO:negb (memory_copy_count s0=?0)=false) by (rewrite BC;reflexivity).
     rewrite ZERO;unfold strlcpy_frame;psimpl;split;[repeat split;first[assumption|reflexivity]|].
     split;[exact BC|]. try rewrite N.add_0_r;try rewrite (N.mod_small _ _ QB);first[exact DX|reflexivity].
 - assert (POS:0<memory_copy_count s0) by (set (n:=memory_copy_count s0) in *;clearbody n;clear - BC;lia).
   assert (DEC:msub 32 (memory_copy_count s0) 1=memory_copy_count s0-1).
   { rewrite msub_sub by (clear - POS;lia);apply N.mod_small;set (n:=memory_copy_count s0) in *;clearbody n;clear - NB;lia. }
   assert (DEST:getmem 32 LittleE 4 (truncating_copy_memory s0 None 0 false) (4+s0 R_ESP)=cdecl_arg s0).
   { change (getmem 32 LittleE 4 (truncating_copy_seed s0 None) (4+s0 R_ESP)=cdecl_arg s0);rewrite truncating_copy_seed_outer by (clear;lia);reflexivity. }
   unfold strlcpy_frame,strlcpy_cursors;psimpl;rewrite DEST,DEC.
   exists 0;rewrite !N.add_0_r,!N.sub_0_r,(N.mod_small _ _ PB),(N.mod_small _ _ QB).
   split;[clear;lia|]. split;[exact POS|]. split;[repeat split;first[assumption|reflexivity]|].
   split;[split;reflexivity|]. split;[reflexivity|intros i I;clear - I;lia].
 - assert (POS:0<memory_copy_count s0) by (set (n:=memory_copy_count s0) in *;clearbody n;clear - BC;lia).
   assert (DEC:msub 32 (memory_copy_count s0) 1=memory_copy_count s0-1).
   { rewrite msub_sub by (clear - POS;lia);apply N.mod_small;set (n:=memory_copy_count s0) in *;clearbody n;clear - NB;lia. }
   assert (DEST:getmem 32 LittleE 4 (truncating_copy_memory s0 None 0 false) (4+s0 R_ESP)=cdecl_arg s0).
   { change (getmem 32 LittleE 4 (truncating_copy_seed s0 None) (4+s0 R_ESP)=cdecl_arg s0);rewrite truncating_copy_seed_outer by (clear;lia);reflexivity. }
   unfold strlcpy_frame,strlcpy_cursors;psimpl;rewrite DEST,DEC.
   exists None,0,false;rewrite !N.add_0_r,!N.sub_0_r,(N.mod_small _ _ PB),(N.mod_small _ _ QB).
   split;[clear;lia|]. split;[exact POS|]. split;[exact I|]. split;[repeat split;first[assumption|reflexivity]|].
   split;[split;reflexivity|]. split;[reflexivity|]. split;[intros i I;clear - I;lia|intro EQ;discriminate].
Qed.
