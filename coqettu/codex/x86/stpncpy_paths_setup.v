Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_byte_copy_word i386_search_arith
 i386_calls i386_call_pair pc_thunk_ax_i386 memset_i386 memset_support.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy i386_bounded_copy_call stpncpy_i386 stpncpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma stpncpy_entry_segment:forall s0 (PRE0:bounded_copy_pre s0) t1,
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x31300,s0)::t1).
Proof.
 intros s0 PRE0 t1. repeat x86_step. unfold stpncpy_frame;psimpl.
 repeat split;try reflexivity;exact (proj1 (proj2 PRE0)).
Qed.
Lemma stpncpy_pushes_segment:forall s0 s (PRE0:bounded_copy_pre s0) t1,
 stpncpy_frame s0 (setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) 0x31305) 0 s /\
 s R_EAX=0x31305 /\s R_EBP=s0 R_EBP /\s R_EDI=s0 R_EDI /\s R_ESI=s0 R_ESI /\s R_EBX=s0 R_EBX ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x31305,s)::t1).
Proof.
 intros s0 s PRE0 t1 PRE. unfold stpncpy_frame in PRE.
 destruct PRE as ((MEM & SP & RD & WR & DF) & AX & BP & DI & SI & BX).
 repeat x86_step. unfold stpncpy_frame,save4_registers;psimpl.
 try rewrite call_setmem_shadow. repeat split;first[reflexivity|assumption].
Qed.
Lemma stpncpy_setup_segment:forall s0 s (PRE0:bounded_copy_pre s0) t1,
 stpncpy_frame s0 (save4_registers s0) 16 s /\s R_EAX=0xb4f9c ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x3130e,s)::t1).
Proof.
 intros s0 s PRE0 t1 PRE. unfold stpncpy_frame in PRE.
 destruct PRE as [(MEM & SP & RD & WR & DF) AX].
 pose proof (getmem_bound 32 LittleE 4 (s0 V_MEM32) (4+s0 R_ESP)) as PB.
 pose proof (getmem_bound 32 LittleE 4 (s0 V_MEM32) (8+s0 R_ESP)) as QB.
 pose proof (bounded_copy_count_bound s0) as NB.
 repeat x86_step. unfold stpncpy_direct,stpncpy_run,stpncpy_frame;psimpl.
 exists None,0. unfold bounded_copy_memory,copy_bytes,bounded_copy_seed,bounded_copy_init;psimpl.
 rewrite !(save4_stack_word s0 None) by lia.
 unfold cdecl_arg,binary_arg2. fold (bounded_copy_count s0).
 rewrite ?(N.mod_small _ _ PB),?(N.mod_small _ _ QB),?(N.mod_small _ _ NB).
 repeat split;try reflexivity;try assumption;try (apply N.le_0_l);try exact I.
 all: try (intros i I;exfalso;exact (N.nlt_0_r i I)).
 all: symmetry;apply N.mod_small;assumption.
Qed.
