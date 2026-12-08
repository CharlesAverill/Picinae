(* Actual memmove entry, backward setup, REP iteration and restore. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_memory_copy memcpy_paths_words.
From Picinae.coqettu.codex.x86 Require Import memmove_i386 i386_array_segments i386_memory_move memmove_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma memmove_entry_segment:forall s0,memory_move_pre s0 ->forall t,
 nextinv' memmove_i386(memmove_invs s0)memmove_exit false((Addr 0x75de7,s0)::t).
Proof.
 intros s0 PRE t;pose proof(proj1(proj2 PRE))as DF.
 repeat array_segment_step;unfold memmove_branch,memmove_entry_frame,cdecl_arg,binary_arg2,memory_copy_count.
 psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma memmove_save_segment:forall s0 s,memmove_back s0 s ->forall t,
 nextinv' memmove_i386(memmove_invs s0)memmove_exit false((Addr 0x75df9,s)::t).
Proof.
 intros s0 s[(MEM & SP & BX & SI & DI & BP & RD & WR & DF)BACK]t.
 repeat array_segment_step;split;[|exact BACK];unfold memmove_saved,save_si_di_memory.
 psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma memmove_end_cursor:forall p n,(4294967295+p+n)mod 2^32=msub 32(p+n)1.
Proof. intros;unfold msub;change(1 mod 2^32)with 1;f_equal;clear;lia. Qed.
Lemma memmove_reverse_cursor:forall p n j,j<n ->
 msub 32(msub 32(p+(n-j))1)1=msub 32(p+(n-(j+1)))1.
Proof.
 intros p n j J;replace(n-j)with((n-(j+1))+1)by(clear - J;lia).
 rewrite N.add_assoc,add_msub_r,msub_mod_l;reflexivity.
Qed.
Lemma memmove_predec_cursor:forall p n,(msub 32 p 1+n)mod 2^32=msub 32(p+n)1.
Proof. intros;rewrite N.add_comm,add_msub_assoc,N.add_comm;reflexivity. Qed.
Lemma memmove_setup_segment:forall s0 s,memmove_saved s0 s ->memory_move_reverse s0 ->forall t,
 nextinv' memmove_i386(memmove_invs s0)memmove_exit false((Addr 0x75dfb,s)::t).
Proof.
 intros s0 s(MEM & SP & BX & BP & RD & WR & DF)BACK t.
 pose proof(save_si_di_stack_word s0 4 ltac:(clear;lia))as DST.
 pose proof(save_si_di_stack_word s0 8 ltac:(clear;lia))as SRC.
 pose proof(save_si_di_stack_word s0 12 ltac:(clear;lia))as COUNT.
 change(getmem 32 LittleE 4(save_si_di_memory s0)(4+s0 R_ESP)=cdecl_arg s0)in DST.
 change(getmem 32 LittleE 4(save_si_di_memory s0)(8+s0 R_ESP)=binary_arg2 s0)in SRC.
 change(getmem 32 LittleE 4(save_si_di_memory s0)(12+s0 R_ESP)=memory_copy_count s0)in COUNT.
 repeat array_segment_step;unfold memmove_rep;split;[exact BACK|];exists 0;split;[clear;lia|].
 unfold memmove_reversing,memory_move_reverse_memory;psimpl;elimstore;psimpl;rewrite DST,SRC,COUNT.
 rewrite ?memmove_end_cursor;repeat split;first[reflexivity|assumption|apply memmove_predec_cursor].
Qed.
