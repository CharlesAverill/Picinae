(* Execute one actual backward REP MOVSB iteration and the final CLD/restore. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_memory_copy memcpy_paths_words.
From Picinae.coqettu.codex.x86 Require Import memmove_i386 i386_array_segments i386_memory_move memmove_support memmove_paths.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma memmove_read_cursor:forall p n j,j<n ->msub 32(p+(n-j))1=(p+(n-(j+1)))mod 2^32.
Proof.
 intros p n j J;replace(n-j)with((n-(j+1))+1)by(clear - J;lia);rewrite N.add_assoc,add_msub_r;reflexivity.
Qed.
Lemma memmove_source_cursor:forall s0 j,memory_move_pre s0 ->memory_move_reverse s0 ->j<memory_copy_count s0 ->
 getmem 32 LittleE 1(memory_move_reverse_memory s0 j)(msub 32(binary_arg2 s0+(memory_copy_count s0-j))1)=
 getmem 32 LittleE 1(s0 V_MEM32)(binary_arg2 s0+(memory_copy_count s0-(j+1))).
Proof.
 intros s0 j PRE BACK J;rewrite memmove_read_cursor,getmem_mod_l by exact J;apply memory_move_reverse_source;assumption.
Qed.
Lemma memmove_store_cursor:forall s0 j,j<memory_copy_count s0 ->
 setmem 32 LittleE 1(memory_move_reverse_memory s0 j)(msub 32(cdecl_arg s0+(memory_copy_count s0-j))1)
 (getmem 32 LittleE 1(s0 V_MEM32)(binary_arg2 s0+(memory_copy_count s0-(j+1))))=memory_move_reverse_memory s0(j+1).
Proof.
 intros s0 j J;rewrite memmove_read_cursor,setmem_mod_l by exact J;apply memory_move_reverse_step.
Qed.
Lemma memmove_remaining_next:forall n j,n-(j+1)=n-1-j.
Proof. intros;lia. Qed.
Lemma memmove_rep_next_cursor:forall p n j,j<n ->
 msub 32(p+(n-j))2=msub 32(p+(n-1-j))1.
Proof.
 intros p n j J;change 2 with(1+1);rewrite msub_add_distr,memmove_reverse_cursor by exact J.
 rewrite memmove_remaining_next;reflexivity.
Qed.
Lemma memmove_rep_segment:forall s0 s,memory_move_pre s0 ->memmove_rep s0 s ->forall t,
 nextinv' memmove_i386(memmove_invs s0)memmove_exit false((Addr 0x75e10,s)::t).
Proof.
 intros s0 s PRE[BACK(j & J & MEM & SP & BX & BP & RD & WR & DF & CX & SI & DI)]t.
 repeat array_segment_step.
 destruct(memory_copy_count s0-j=?0)eqn:BC in XS;ISA_step_and_simplify XS.
 all: destruct XS as[STORE JUMP];rewrite STORE,JUMP,exitof_some;clear STORE JUMP.
 all: repeat array_segment_step.
 - assert(LAST:j=memory_copy_count s0)by(set(count:=memory_copy_count s0)in *;clearbody count;clear - J BC;lia).
   subst j;unfold memmove_done,memmove_reversing;psimpl;elimstore;psimpl;split;[exact BACK|];repeat split;first[reflexivity|assumption].
 - assert(JW:j<memory_copy_count s0)by(set(count:=memory_copy_count s0)in *;clearbody count;clear - J BC;lia).
   pose proof(memmove_source_cursor s0 j PRE BACK JW)as READ.
   pose proof(memcpy_counter_decrement(memory_copy_count s0)j JW(memory_copy_count_bound s0))as DEC.
   unfold memmove_rep;split;[exact BACK|];exists(j+1);split;[clear - JW;lia|].
   unfold memmove_reversing;psimpl;elimstore;psimpl;rewrite READ,memmove_store_cursor by exact JW.
   rewrite DEC,memmove_remaining_next;repeat split;first[reflexivity|assumption|apply memmove_rep_next_cursor;exact JW].
Qed.
