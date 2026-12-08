Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_byte_copy_word i386_search_arith
 i386_calls i386_call_pair i386_zero_call pc_thunk_ax_i386 memset_i386 memset_support.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy i386_bounded_copy_call stpncpy_i386 stpncpy_support stpncpy_call_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma stpncpy_pad_setup_segment:forall s0 s (PRE0:bounded_copy_pre s0) t1,stpncpy_padding s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x313d6,s)::t1).
Proof.
 intros s0 s PRE0 t1 (h & k & z & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST & ZLEGAL) & STOP & SI & CX).
 assert (FIT:k+(if z then 1 else 0)<=bounded_copy_count s0).
 { destruct z;[pose proof (ZLEGAL eq_refl) as [POS ZERO]|rewrite N.add_0_r;exact K].
   set (n:=bounded_copy_count s0) in *;clearbody n;clear - POS;lia. }
 pose proof (bounded_copy_terminated_word s0 h k z 32 PRE0 FIT ltac:(lia)) as GOT.
 rewrite bounded_copy_got_word in GOT.
 repeat x86_step. unfold stpncpy_ready,stpncpy_frame;psimpl.
 try rewrite !deep_saved_word_frame by lia. rewrite GOT.
 exists h,k,z. rewrite setmem_mod_r. split;[repeat split;first[reflexivity|assumption]|].
 exact (conj STOP (conj HIST (conj FIT (conj eq_refl eq_refl)))).
Qed.
Lemma bounded_copy_saved_register:forall s0 h k di m,
 bounded_copy_pre s0 ->bounded_copy_result s0 h k di m ->
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 16)=s0 R_EBX /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 12)=s0 R_ESI /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 8)=s0 R_EDI /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_EBP.
Proof.
 intros s0 h k di m PRE RESULT. repeat split;
 rewrite (bounded_copy_result_stack s0 h k di m) by (try exact PRE;try exact RESULT;lia);
 rewrite bounded_copy_pad_saved by (repeat first[reflexivity|left;reflexivity|right]);
 first [apply (save4_load_bx s0 None)|apply (save4_load_si s0 None)|apply (save4_load_di s0 None)|apply (save4_load_bp s0 None)];
 apply (proj1 PRE);reflexivity.
Qed.
Lemma stpncpy_restore_segment:forall s0 s (PRE0:bounded_copy_pre s0) t1,stpncpy_after s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x313e6,s)::t1).
Proof.
 intros s0 s PRE0 t1 (h & k & di & (MEM & SP & RD & WR & DF) & STOP & HIST & RESULT & SI).
 destruct (bounded_copy_saved_register s0 h k di (s V_MEM32) PRE0 RESULT) as (BX & SIVAL & DI & BP).
 pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
 repeat x86_step. unfold stpncpy_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
 rewrite BX,SIVAL,DI,BP. try rewrite (N.mod_small (s0 R_ESP) (2^32) SPB).
 exists h,k,di. split;[exact STOP|]. split;[exact HIST|]. split;[exact RESULT|].
 repeat split;first[reflexivity|assumption].
Qed.
