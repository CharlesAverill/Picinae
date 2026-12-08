(* strtok_r pointer-cell, original source, nested stack seed and frame protection. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_memory i386_strings i386_span_outer i386_span_stack.

From Picinae.coqettu.codex.x86 Require Import i386_span_transport i386_accept_span i386_accept_stack.

From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strtok_r_state(s0:store):=getmem 32 LittleE 4(s0 V_MEM32)(12+s0 R_ESP).
Definition strtok_r_input s0:=if cdecl_arg s0=?0 then getmem 32 LittleE 4 (s0 V_MEM32) (strtok_r_state s0) else cdecl_arg s0.
Definition strtok_r_protected s0 p n:=~overlap 32 (span_outer_window s0) 160 p n.
Definition strtok_r_pre s0:=models x86typctx s0 /\strtok_r_protected s0 (strtok_r_state s0) 4 /\
 (strtok_r_input s0<>0 ->s0 R_DF=0 /\
  (forall k,nonzero_prefix (s0 V_MEM32) (strtok_r_input s0) k ->strtok_r_protected s0 (strtok_r_input s0+k) 4) /\
  (forall r,nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r ->span_outer_avoids s0 (binary_arg2 s0+r) 1)).
Definition strtok_r_m1 s0:=setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) (s0 R_ESI).
Definition strtok_r_m2 s0:=setmem 32 LittleE 4 (strtok_r_m1 s0) (msub 32 (s0 R_ESP) 8) (s0 R_EBX).
Definition strtok_r_m3 s0:=setmem 32 LittleE 4 (strtok_r_m2 s0) (msub 32 (s0 R_ESP) 12) 0x764b5.
Definition strtok_r_m4 s0:=setmem 32 LittleE 4 (strtok_r_m3 s0) (msub 32 (s0 R_ESP) 24) (binary_arg2 s0).
Definition strtok_r_m5 s0:=setmem 32 LittleE 4 (strtok_r_m4 s0) (msub 32 (s0 R_ESP) 28) (strtok_r_input s0).
Definition strtok_r_m6 s0:=setmem 32 LittleE 4 (strtok_r_m5 s0) (msub 32 (s0 R_ESP) 32) 0x764d3.
Definition strtok_r_saved s0 m:=getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_ESI /\getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 8)=s0 R_EBX.
Definition strtok_r_seed_frame s0 m depth s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\s R_ESI=strtok_r_input s0 /\s R_EBX=0xb4f9c /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Lemma strtok_r_protected_shrink:forall s0 p n,strtok_r_protected s0 p n ->span_outer_avoids s0 p n.
Proof. intros;eapply noverlap_shrink;[|exact H];rewrite msub_diag;clear;lia. Qed.
Lemma strtok_r_protected_slot:forall s0 p n d,strtok_r_protected s0 p n ->d<=144 ->~overlap 32 (msub 32 (s0 R_ESP) d) 4 p n.
Proof.
 intros s0 p n d NO D;eapply noverlap_shrink;[|exact NO];unfold span_outer_window;rewrite stack_depth_difference,msub_sub by exact D;rewrite N.mod_small by (clear - D;lia);clear - D;lia.
Qed.
Lemma strtok_r_protected_above:forall s0 p n off,strtok_r_protected s0 p n ->off<=12 ->~overlap 32 (off+s0 R_ESP) 4 p n.
Proof.
 intros s0 p n off NO OFF;eapply noverlap_shrink;[|exact NO];unfold span_outer_window;rewrite (N.add_comm off (s0 R_ESP)),msub_msub_distr,add_msub_l,mp2_add_l;rewrite N.mod_small by (clear - OFF;lia);clear - OFF;lia.
Qed.
Lemma strtok_r_m3_frame:forall s0,span_outer_memory_frame s0 (strtok_r_m3 s0).
Proof.
 intro;unfold strtok_r_m3,strtok_r_m2,strtok_r_m1;repeat (apply span_outer_store_frame;[clear;lia|clear;lia|]);intros a n NO;reflexivity.
Qed.
Lemma strtok_r_m6_frame:forall s0,span_outer_memory_frame s0 (strtok_r_m6 s0).
Proof.
 intro;unfold strtok_r_m6,strtok_r_m5,strtok_r_m4;do 3 (apply span_outer_store_frame;[clear;lia|clear;lia|]);apply strtok_r_m3_frame.
Qed.
Lemma strtok_r_m3_saved:forall s0,models x86typctx s0 ->strtok_r_saved s0 (strtok_r_m3 s0).
Proof.
 intros s0 MDL;unfold strtok_r_saved,strtok_r_m3,strtok_r_m2,strtok_r_m1;split;rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply MDL;reflexivity.
Qed.
Lemma strtok_r_m6_saved:forall s0,models x86typctx s0 ->strtok_r_saved s0 (strtok_r_m6 s0).
Proof.
 intros s0 MDL;pose proof (strtok_r_m3_saved s0 MDL) as [SI BX];unfold strtok_r_saved,strtok_r_m6,strtok_r_m5,strtok_r_m4;split;do 3 (rewrite deep_saved_word_frame by (clear;lia));assumption.
Qed.
Lemma strtok_r_m3_state:forall s0,strtok_r_pre s0 ->getmem 32 LittleE 4 (strtok_r_m3 s0) (strtok_r_state s0)=getmem 32 LittleE 4 (s0 V_MEM32) (strtok_r_state s0).
Proof. intros s0 PRE;apply strtok_r_m3_frame;apply strtok_r_protected_shrink;exact (proj1 (proj2 PRE)). Qed.
Lemma strtok_r_input_bound:forall s0,strtok_r_input s0<2^32.
Proof. intro;unfold strtok_r_input;destruct (_=?0);unfold cdecl_arg;apply getmem_bound. Qed.
Lemma strtok_r_input_byte_safe:forall s0 k,strtok_r_pre s0 ->strtok_r_input s0<>0 ->nonzero_prefix (s0 V_MEM32) (strtok_r_input s0) k ->span_outer_avoids s0 (strtok_r_input s0+k) 1.
Proof.
 intros s0 k PRE NZ PREFIX;pose proof (proj1 (proj2 ((proj2 (proj2 PRE)) NZ)) k PREFIX) as NO;apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;apply strtok_r_protected_shrink;exact NO];rewrite msub_diag;clear;lia.
Qed.
Lemma strtok_r_seed_prefix_reads:forall s0 m,strtok_r_pre s0 ->strtok_r_input s0<>0 ->span_outer_memory_frame s0 m ->
 span_prefix_reads (s0 V_MEM32) m (strtok_r_input s0) /\span_prefix_reads (s0 V_MEM32) m (binary_arg2 s0).
Proof.
 intros s0 m PRE NZ FRAME;split;intros k PREFIX;apply FRAME.
 - apply strtok_r_input_byte_safe;assumption.
 - exact (proj2 (proj2 ((proj2 (proj2 PRE)) NZ)) k PREFIX).
Qed.
Lemma strtok_r_callee_args:forall s0 sc,strtok_r_seed_frame s0 (strtok_r_m6 s0) 32 sc ->cdecl_arg sc=strtok_r_input s0 /\binary_arg2 sc=binary_arg2 s0.
Proof.
 intros s0 sc (MEM & SP & SI & BX & DI & BP & RD & WR & DF);unfold cdecl_arg at 1;unfold binary_arg2 at 1;rewrite MEM,SP;psimpl;unfold strtok_r_m6,strtok_r_m5,strtok_r_m4;split;rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;first[apply strtok_r_input_bound|unfold binary_arg2;apply getmem_bound].
Qed.
Lemma strtok_r_reject_callee_pre:forall s0 sc,strtok_r_pre s0 ->strtok_r_input s0<>0 ->models x86typctx sc ->strtok_r_seed_frame s0 (strtok_r_m6 s0) 32 sc ->span_pre sc.
Proof.
 intros s0 sc PRE NZ MDL F;pose proof (strtok_r_callee_args s0 sc F) as [P Q].
 pose proof (strtok_r_seed_prefix_reads s0 (strtok_r_m6 s0) PRE NZ (strtok_r_m6_frame s0)) as [INPUT REJECT].
 split;[exact MDL|];split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 F))))))))|];split.
 - intros k PREFIX;rewrite P,(proj1 F) in PREFIX;pose proof (span_prefix_transport_back _ _ _ k INPUT PREFIX) as ORIG.
   unfold span_input_avoids,span_window;rewrite P,(proj1 (proj2 F));psimpl;eapply descending_stack_subregion with (total:=144);[clear;lia|clear;lia|].
   apply strtok_r_protected_shrink;exact (proj1 (proj2 ((proj2 (proj2 PRE)) NZ)) k ORIG).
 - intros r PREFIX;rewrite Q,(proj1 F) in PREFIX;pose proof (span_prefix_transport_back _ _ _ r REJECT PREFIX) as ORIG.
   unfold span_input_avoids,span_window;rewrite Q,(proj1 (proj2 F));psimpl;eapply descending_stack_subregion with (total:=144);[clear;lia|clear;lia|exact (proj2 (proj2 ((proj2 (proj2 PRE)) NZ)) r ORIG)].
Qed.

Lemma strtok_r_accept_callee_pre:forall s0 sc,strtok_r_pre s0 ->strtok_r_input s0<>0 ->models x86typctx sc ->strtok_r_seed_frame s0 (strtok_r_m6 s0) 32 sc ->accept_span_pre sc.
Proof.
 intros s0 sc PRE NZ MDL F;pose proof (strtok_r_callee_args s0 sc F) as [P Q].
 pose proof (strtok_r_seed_prefix_reads s0 (strtok_r_m6 s0) PRE NZ (strtok_r_m6_frame s0)) as [INPUT DELIM].
 split;[exact MDL|];split.
 - intros r PREFIX;rewrite Q,(proj1 F) in PREFIX;pose proof (span_prefix_transport_back _ _ _ r DELIM PREFIX) as ORIG.
   unfold accept_span_avoids,accept_span_table;rewrite Q,(proj1 (proj2 F));psimpl.
   eapply descending_stack_subregion with (total:=144);[clear;lia|clear;lia|exact (proj2 (proj2 ((proj2 (proj2 PRE)) NZ)) r ORIG)].
 - intros D k PREFIX;rewrite P,(proj1 F) in PREFIX;pose proof (span_prefix_transport_back _ _ _ k INPUT PREFIX) as ORIG.
   unfold accept_span_avoids,accept_span_table;rewrite P,(proj1 (proj2 F));psimpl.
   eapply descending_stack_subregion with (total:=144);[clear;lia|clear;lia|apply strtok_r_input_byte_safe;assumption].
Qed.
Lemma strtok_r_accept_compose_frame:forall s0 sc m,sc R_ESP=msub 32 (s0 R_ESP) 32 ->span_outer_memory_frame s0 (sc V_MEM32) ->accept_span_memory_frame sc m ->span_outer_memory_frame s0 m.
Proof.
 intros s0 sc m SP SEED FRAME a n NO;unfold accept_span_memory_frame,accept_span_table in FRAME;rewrite SP in FRAME;psimpl in FRAME.
 rewrite (FRAME a n);[apply SEED;exact NO|apply (descending_stack_subregion (s0 R_ESP) 144 72 40 a n);try (clear;lia);exact NO].
Qed.

Lemma strtok_r_state_cell_read:forall s0 m,span_outer_memory_frame s0 m ->
 getmem 32 LittleE 4 m(12+s0 R_ESP)=strtok_r_state s0.
Proof.
 intros s0 m MF;rewrite(span_outer_above_read s0 m 12 MF ltac:(clear;lia));reflexivity.
Qed.
Lemma strtok_r_state_bound:forall s0,strtok_r_state s0<2^32.
Proof. intro;unfold strtok_r_state;apply getmem_bound. Qed.
