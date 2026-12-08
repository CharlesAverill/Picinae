Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_strings i386_binary_call i386_bounded_copy i386_memory_copy.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_memory i386_truncating_words strlcpy_i386 strlcpy_linked strlcpy_support strlcpy_length.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strlcpy_terminate_segment:forall s0 s (PRE0:truncating_copy_pre s0) t1,strlcpy_terminate s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x31575,s)::t1).
Proof.
 intros s0 s PRE0 t1 (h & k & z & POS & STOP & H & (MEM & SP & DI & RD & WR & DF) & [AX DX]).
 pose proof (proj1 STOP) as K;pose proof (strlcpy_limit_bound s0) as LB;assert (KB:k<2^32) by (clear - K LB;lia).
 pose proof (truncating_copy_memory_outer s0 h k true 4 PRE0 (strlcpy_written_fits s0 k true POS K) ltac:(clear;lia)) as DEST.
 assert (NZ:(memory_copy_count s0=?0)=false) by (apply N.eqb_neq;clear - POS;lia).
 repeat x86_step;unfold strlcpy_before_pic,strlcpy_frame;psimpl.
 rewrite truncating_copy_write_zero,DEST;fold (cdecl_arg s0);psimpl;try rewrite (N.mod_small k (2^32) KB);try rewrite NZ.
 exists h,k;split;[exact STOP|]. split;[exact H|]. split;[repeat split;first[assumption|reflexivity]|]. split;first[assumption|reflexivity].
Qed.
Lemma strlcpy_pic_segment:forall s0 s t1,strlcpy_before_pic s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x3157e,s)::t1).
Proof.
 intros s0 s t1 (h & k & STOP & H & (MEM & SP & DI & RD & WR & DF) & SI & DX).
 repeat x86_step;unfold strlcpy_after_pic,strlcpy_pic_memory;psimpl.
 exists h,k;split;[exact STOP|]. split;[exact H|]. repeat split;first[assumption|reflexivity].
Qed.
Lemma strlcpy_length_setup_segment:forall s0 s t1,strlcpy_after_pic s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x31583,s)::t1).
Proof.
 intros s0 s t1 (h & k & STOP & H & MEM & SP & DI & SI & DX & BX & RD & WR & DF).
 repeat x86_step;unfold strlcpy_before_length,strlcpy_call_memory;psimpl.
 exists h,k;split;[exact STOP|]. split;[exact H|]. split;[rewrite setmem_mod_r;reflexivity|]. repeat split;first[assumption|reflexivity].
Qed.
Lemma strlcpy_restore_segment:forall s0 s (PRE0:truncating_copy_pre s0) t1,strlcpy_after_length s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x31592,s)::t1).
Proof.
 intros s0 s PRE0 t1 (h & k & rest & STOP & H & FIRST & MEM & SP & DI & SI & AX & RD & WR & DF).
 pose proof (strlcpy_final_written_fits s0 k (proj1 STOP)) as FIT.
 pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
 pose proof (proj1 PRE0 R_EBX 32 eq_refl) as BXB.
 pose proof (proj1 PRE0 R_ESI 32 eq_refl) as SIB.
 pose proof (proj1 PRE0 R_EDI 32 eq_refl) as DIB.
 pose proof (proj1 PRE0 R_EBP 32 eq_refl) as BPB.
 assert (LOAD:forall depth,depth=4 \/depth=8 \/depth=12 \/depth=16 ->
 getmem 32 LittleE 4 (truncating_copy_endmem s0 h k) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (save4_memory s0 None) (msub 32 (s0 R_ESP) depth)).
 { intros depth D;rewrite truncating_endmem_stack_word by (first[exact PRE0|exact FIT|clear - D;lia]);rewrite truncating_call_seed_saved by exact D;reflexivity. }
 repeat x86_step;unfold strlcpy_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
 rewrite !LOAD by (clear;tauto).
 rewrite (save4_load_bx s0 None BXB),(save4_load_si s0 None SIB),(save4_load_di s0 None DIB),(save4_load_bp s0 None BPB),(N.mod_small _ _ SPB).
 rewrite (N.add_comm rest k),(N.mod_small (k+rest) (2^32) (proj1 FIRST)).
 exists h,k,(k+rest);split;[exact STOP|]. split;[exact H|]. split;[exact FIRST|].
 split;[repeat split;first[assumption|reflexivity]|exact DF].
Qed.
