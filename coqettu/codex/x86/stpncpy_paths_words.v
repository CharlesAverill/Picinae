Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_byte_copy_word i386_search_arith
 i386_calls i386_call_pair pc_thunk_ax_i386 memset_i386 memset_support.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy i386_bounded_copy_call stpncpy_i386 stpncpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma bounded_copy_difference:forall s0 k,k<=bounded_copy_count s0 ->
 msub 32 (bounded_copy_count s0) k=bounded_copy_count s0-k.
Proof.
 intros s0 k K. pose proof (bounded_copy_count_bound s0) as B.
 rewrite msub_sub by exact K. apply N.mod_small.
 set (n:=bounded_copy_count s0) in *;clearbody n;clear - B;lia.
Qed.
Lemma bounded_copy_remaining_load:forall s0 k,bounded_copy_pre s0 ->k<=bounded_copy_count s0 ->
 getmem 32 LittleE 4 (bounded_copy_memory s0 (Some k) k) (msub 32 (s0 R_ESP) 36)=bounded_copy_count s0-k.
Proof.
 intros s0 k PRE K. unfold bounded_copy_memory. rewrite copy_bytes_frame.
 - unfold bounded_copy_seed. rewrite getmem_setmem by lia. apply N.mod_small.
   pose proof (bounded_copy_count_bound s0) as B. set (n:=bounded_copy_count s0) in *;clearbody n;clear - B;lia.
 - eapply noverlap_shrink;[|apply bounded_copy_stack_protected;[exact PRE|lia]]. rewrite msub_diag;exact K.
Qed.
Lemma stpncpy_word_setup_segment:forall s0 s t1,stpncpy_direct s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x31360,s)::t1).
Proof.
 intros s0 s t1 (h & k & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & AX & DX & CX).
 pose proof (bounded_copy_count_bound s0) as NB.
 pose proof (search_word_endpoint (bounded_copy_count s0) k NB K) as END.
 repeat x86_step. unfold stpncpy_words,stpncpy_word_state,stpncpy_run,stpncpy_frame;psimpl.
 exists h,k,(k+N.land (bounded_copy_count s0-k) 4294967292).
 repeat split;try (first[reflexivity|assumption|exact (proj1 END)|exact (proj1 (proj2 END))|exact (proj2 (proj2 END))]).
 all: f_equal;set (n:=bounded_copy_count s0) in *;clearbody n;set (q:=binary_arg2 s0) in *;clearbody q;clear - K;lia.
Qed.
Lemma stpncpy_word_head_segment:forall s0 s (PRE0:bounded_copy_pre s0) t1,stpncpy_words s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x31388,s)::t1).
Proof.
 intros s0 s PRE0 t1 (h & k & e & ((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & KE & EN & MULT & AX & DX & BP & DI).
 repeat x86_step.
 all: unfold stpncpy_direct,stpncpy_word_scan,stpncpy_word_state,stpncpy_run,stpncpy_frame;psimpl;elimstore;psimpl;
   rewrite bounded_copy_difference by exact K;rewrite bounded_copy_save_remaining by assumption.
 - exists (Some k),k. cbn [bounded_copy_history]. repeat split;try reflexivity;try assumption.
 - exists k,e. cbn [bounded_copy_history]. repeat split;try reflexivity;try assumption.
   apply search_word_room;try assumption. intro E;subst e. rewrite N.eqb_refl in BC;discriminate.
Qed.
Lemma stpncpy_word_store_segment:forall s0 s (PRE0:bounded_copy_pre s0) t1,stpncpy_word_store s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x31380,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & e & (((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & KE & EN & MULT & AX & DX & BP & DI) & ROOM & BX & MASK).
 pose proof (getmem_bound 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k)) as WB.
 repeat x86_step. unfold stpncpy_words,stpncpy_word_state,stpncpy_run,stpncpy_frame;psimpl;elimstore;psimpl.
 rewrite ?(N.mod_small _ _ WB),bounded_copy_step4.
 exists (Some k),(k+4),e. cbn [bounded_copy_history].
 split.
 - split;[repeat split;first[reflexivity|assumption]|]. split.
   + set (n:=bounded_copy_count s0) in *;clearbody n;clear - ROOM EN;lia.
   + split.
     * apply prefix_advance4;[exact PREFIX|rewrite getmem_mod_l;exact MASK].
     * cbn [bounded_copy_history];lia.
 - split;[exact ROOM|]. split;[exact EN|]. split.
   + apply search_word_multiple_next;assumption.
   + repeat split;try reflexivity;try assumption;f_equal;clear;lia.
Qed.
Lemma stpncpy_word_scan_segment:forall s0 s (PRE0:bounded_copy_pre s0) t1,stpncpy_word_scan s0 s ->
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit false ((Addr 0x31394,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & e & (((MEM & SP & RD & WR & DF) & K & PREFIX & HIST) & KE & EN & MULT & AX & DX & BP & DI) & ROOM & SI).
 assert (POS:k<bounded_copy_count s0) by (set (n:=bounded_copy_count s0) in *;clearbody n;clear - ROOM EN;lia).
 pose proof (bounded_copy_source_word s0 (Some k) k PRE0 POS PREFIX) as READ.
 pose proof (bounded_copy_remaining_load s0 k PRE0 K) as REMAINING.
 repeat x86_step.
 all: unfold stpncpy_direct,stpncpy_word_store,stpncpy_word_state,stpncpy_run,stpncpy_frame;psimpl;elimstore;psimpl;rewrite READ in *.
 - exists k,e. split.
   + repeat split;first[reflexivity|assumption].
   + split;[exact ROOM|]. split;[reflexivity|].
     unfold zero_mask32. psimpl;csimpl. unfold N.lnot in BC. cbn [N.ones] in BC.
     rewrite (N.land_comm (_ ⊖ 16843009)) in BC;exact BC.
 - rewrite REMAINING. exists (Some k),k. repeat split;first[reflexivity|assumption].
Qed.
