Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_byte_search.
From Picinae.coqettu.codex.x86 Require Import i386_conditional_copy memccpy_i386 memccpy_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma memccpy_entry_segment:forall s0 (PRE0:conditional_copy_pre s0) t1,
 nextinv memccpy_i386 (memccpy_invs s0) memccpy_exit false ((Addr 0x30e00,s0)::t1).
Proof.
 intros s0 PRE0 t1.
 repeat x86_step.
 all: unfold memccpy_align,memccpy_tail,memccpy_bytes,conditional_copy_frame,memccpy_cursors,conditional_copy_memory,conditional_copy_seed;psimpl.
 all: fold (save4_registers s0).
 all: try (exists None;exists 0;split;[exact I|]).
 all: try (exists 0).
 all: rewrite !N.add_0_r,!N.sub_0_r.
 all: repeat split;try reflexivity;try apply N.le_0_l.
 all: try (intros i I;clear - I;lia).
 all: try (unfold cdecl_arg,binary_arg2,conditional_copy_count,conditional_copy_char;rewrite N.mod_small by apply getmem_bound;reflexivity).
 all: try (unfold cdecl_arg,binary_arg2,conditional_copy_count,conditional_copy_char;reflexivity).
Qed.
Lemma memccpy_absent_segment:forall s0 s t1,memccpy_absent s0 s ->
 nextinv memccpy_i386 (memccpy_invs s0) memccpy_exit false ((Addr 0x30ee1,s)::t1).
Proof.
 intros s0 s t1 (h & H & (MEM & SP & RD & WR & DF) & PREFIX).
 repeat x86_step;unfold memccpy_prepop,conditional_copy_frame;psimpl.
 exists h,(conditional_copy_count s0);split;[clear;lia|]. split;[exact H|].
 split;[repeat split;first[assumption|reflexivity]|]. left;repeat split;first[assumption|reflexivity].
Qed.
Lemma memccpy_hit_segment:forall s0 s t1,memccpy_hit s0 s ->
 nextinv memccpy_i386 (memccpy_invs s0) memccpy_exit false ((Addr 0x30ed6,s)::t1).
Proof.
 intros s0 s t1 (h & k & K & H & (MEM & SP & RD & WR & DF) & AX & PREFIX & BYTE).
 x86_step;unfold memccpy_prepop,conditional_copy_frame;psimpl.
 replace (1+cdecl_arg s0+k) with (cdecl_arg s0+k+1) by (generalize (cdecl_arg s0);clear;intros;lia).
 exists h,(k+1);split;[clear - K;lia|]. split;[apply (conditional_copy_history_advance h k (k+1) ltac:(clear;lia) H)|].
 split;[repeat split;first[assumption|reflexivity]|]. right;exists k;repeat split;first[assumption|reflexivity].
Qed.
Lemma memccpy_restore_segment:forall s0 s (PRE0:conditional_copy_pre s0) t1,memccpy_prepop s0 s ->
 nextinv memccpy_i386 (memccpy_invs s0) memccpy_exit false ((Addr 0x30ed9,s)::t1).
Proof.
 intros s0 s PRE0 t1 (h & k & K & H & (MEM & SP & RD & WR & DF) & RESULT).
 pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
 pose proof (proj1 PRE0 R_EBX 32 eq_refl) as BXB.
 pose proof (proj1 PRE0 R_ESI 32 eq_refl) as SIB.
 pose proof (proj1 PRE0 R_EDI 32 eq_refl) as DIB.
 pose proof (proj1 PRE0 R_EBP 32 eq_refl) as BPB.
 assert (LOAD:forall depth,depth=4 \/depth=8 \/depth=12 \/depth=16 ->
 getmem 32 LittleE 4 (conditional_copy_memory s0 h k) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (save4_registers s0) (msub 32 (s0 R_ESP) depth)).
 { intros depth D;rewrite conditional_copy_saved_slot by (first[exact PRE0|exact K|clear - D;lia]);apply conditional_copy_seed_saved;exact D. }
 repeat x86_step;unfold memccpy_post,cdecl_leaf_frame,conditional_copy_reference;psimpl.
 exists h,k;split;[exact K|]. split;[exact H|].
 rewrite !LOAD by (clear;tauto).
 change (getmem 32 LittleE 4 (save4_registers s0) (msub 32 (s0 R_ESP) 16)) with (getmem 32 LittleE 4 (save4_memory s0 None) (msub 32 (s0 R_ESP) 16)).
 rewrite (save4_load_bx s0 None BXB).
 change (save4_registers s0) with (save4_memory s0 None).
 rewrite (save4_load_si s0 None SIB),(save4_load_di s0 None DIB),(save4_load_bp s0 None BPB),(N.mod_small _ _ SPB).
 repeat split;first[assumption|reflexivity].
Qed.
