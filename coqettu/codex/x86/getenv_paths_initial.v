Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_strings i386_calls.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack getenv_initial getenv_i386 getenv_linked getenv_invariants.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma getenv_entry_segment:forall s0 t1,
 nextinv getenv_linked (getenv_invs s0) getenv_exit false ((Addr 0x501d7,s0)::t1).
Proof.
 intros;repeat x86_step;unfold getenv_initial_saved,getenv_exact_frame,getenv_m1,save4_registers;psimpl;repeat split;reflexivity.
Qed.
Lemma getenv_pic_segment:forall s0 s t1,getenv_initial_saved s0 (getenv_m1 s0) 16 s ->
 nextinv getenv_linked (getenv_invs s0) getenv_exit false ((Addr 0x501db,s)::t1).
Proof.
 intros s0 s t1 [(MEM & SP & RD & WR) (DI & SI & BP)].
 repeat x86_step;unfold getenv_initial_saved,getenv_exact_frame,getenv_m2;psimpl.
 repeat split;first[reflexivity|assumption].
Qed.
Lemma getenv_setup_segment:forall s0 s t1,getenv_initial_saved s0 (getenv_m2 s0) 16 s /\s R_EBX=0x501e0 ->
 nextinv getenv_linked (getenv_invs s0) getenv_exit false ((Addr 0x501e0,s)::t1).
Proof.
 intros s0 s t1 [[(MEM & SP & RD & WR) (DI & SI & BP)] BX].
 assert (READ:getmem 32 LittleE 4 (getenv_m2 s0) (4+s0 R_ESP)=cdecl_arg s0).
 { unfold getenv_m2,getenv_m1,save4_registers.
   rewrite (N.add_comm 4 (s0 R_ESP)),!deep_stack_word_frame by lia;unfold cdecl_arg;f_equal;clear;lia. }
 repeat x86_step;unfold getenv_before_search,getenv_exact_frame,getenv_m4,getenv_m3,getenv_got;psimpl.
 rewrite READ;repeat split;first[reflexivity|assumption].
Qed.
