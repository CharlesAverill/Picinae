(* strspn's40-byte write frame, saved words and original byte-read transports. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_memory i386_byte_fill i386_byte_set i386_strings i386_span_outer i386_span_transport.
From Picinae.coqettu.codex.x86 Require Import i386_accept_span.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition accept_span_table s0:=msub 32 (s0 R_ESP) 40.
Definition accept_span_memory_frame s0 m:=memory_region_frame (s0 V_MEM32) m (accept_span_table s0) 40.
Definition accept_span_avoids s0 p:=~overlap 32 (accept_span_table s0) 40 p 1.
Definition accept_span_pre s0:=models x86typctx s0 /\
 (forall r,nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r ->accept_span_avoids s0 (binary_arg2 s0+r)) /\
 (getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0)<>0 ->forall k,nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k ->accept_span_avoids s0 (cdecl_arg s0+k)).
Definition accept_span_m1 s0:=setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) (s0 R_ESI).
Definition accept_span_m2 s0:=setmem 32 LittleE 4 (accept_span_m1 s0) (msub 32 (s0 R_ESP) 8) (s0 R_EBX).
Definition accept_span_saved s0 m:=getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_ESI /\getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 8)=s0 R_EBX.
Lemma accept_span_stack_store_frame:forall s0 m d v,4<=d ->d<=40 ->accept_span_memory_frame s0 m ->accept_span_memory_frame s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) v).
Proof.
 intros s0 m d v LO HI OLD;unfold accept_span_memory_frame in *.
 assert (ADDR:msub 32 (s0 R_ESP) d=(accept_span_table s0+(40-d)) mod 2^32).
 { unfold accept_span_table;replace 40 with (d+(40-d)) at 1 by (clear - HI;lia);rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt;reflexivity. }
 rewrite ADDR,setmem_mod_l;apply byte_fill_frame_store;[clear - LO HI;lia|exact OLD].
Qed.
Lemma accept_span_initial_frame:forall s0,accept_span_memory_frame s0 (accept_span_m2 s0).
Proof.
 intro;unfold accept_span_m2,accept_span_m1;repeat (apply accept_span_stack_store_frame;[clear;lia|clear;lia|]);intros a n NO;reflexivity.
Qed.
Lemma accept_span_initial_saved:forall s0,models x86typctx s0 ->accept_span_saved s0 (accept_span_m2 s0).
Proof.
 intros s0 MDL;unfold accept_span_saved,accept_span_m2,accept_span_m1;split;rewrite ?deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply MDL;reflexivity.
Qed.
Lemma accept_span_above_read:forall s0 m off,accept_span_memory_frame s0 m ->off<=12 ->getmem 32 LittleE 4 m (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof. intros;apply H;apply span_outer_above_avoids;clear - H0;lia. Qed.
Lemma accept_span_accept_reads:forall s0 m,accept_span_pre s0 ->accept_span_memory_frame s0 m ->span_prefix_reads (s0 V_MEM32) m (binary_arg2 s0).
Proof. intros s0 m PRE FRAME r PREFIX;apply FRAME;exact ((proj1 (proj2 PRE)) r PREFIX). Qed.
Lemma accept_span_input_reads:forall s0 m,accept_span_pre s0 ->accept_span_memory_frame s0 m ->getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0)<>0 ->span_prefix_reads (s0 V_MEM32) m (cdecl_arg s0).
Proof. intros s0 m PRE FRAME NZ k PREFIX;apply FRAME;exact ((proj2 (proj2 PRE)) NZ k PREFIX). Qed.
Lemma accept_table_above_read:forall s0 old new off,memory_region_frame old new (accept_span_table s0) 32 ->off<=4 ->
 getmem 32 LittleE 4 new (off+msub 32 (s0 R_ESP) 8)=getmem 32 LittleE 4 old (off+msub 32 (s0 R_ESP) 8).
Proof.
 intros s0 old new off FRAME OFF;apply FRAME;unfold accept_span_table.
 replace (msub 32 (s0 R_ESP) 40) with (msub 32 (msub 32 (s0 R_ESP) 8) 32) by (psimpl;reflexivity).
 apply span_outer_above_avoids;clear - OFF;lia.
Qed.
Lemma accept_table_preserves_saved:forall s0 old new,memory_region_frame old new (accept_span_table s0) 32 ->accept_span_saved s0 old ->accept_span_saved s0 new.
Proof.
 intros s0 old new FRAME [SI BX];unfold accept_span_saved;split.
 - pose proof (accept_table_above_read s0 old new 4 FRAME ltac:(clear;lia)) as READ;psimpl in READ;rewrite READ;exact SI.
 - pose proof (accept_table_above_read s0 old new 0 FRAME ltac:(clear;lia)) as READ;psimpl in READ;rewrite READ;exact BX.
Qed.
Lemma accept_span_table_store_frame:forall s0 old new,accept_span_memory_frame s0 old ->memory_region_frame old new (accept_span_table s0) 32 ->accept_span_memory_frame s0 new.
Proof.
 intros s0 old new OUTER TABLE a n NO;rewrite (TABLE a n);[apply OUTER;exact NO|].
 eapply noverlap_shrink;[|exact NO];rewrite msub_diag;clear;lia.
Qed.
Lemma accept_span_insert_frame:forall s0 m c,c<256 ->accept_span_memory_frame s0 m ->accept_span_memory_frame s0 (byte_set_insert m (accept_span_table s0) c).
Proof. intros;apply (accept_span_table_store_frame s0 m _ H0 (byte_set_insert_frame m (accept_span_table s0) c H)). Qed.
Lemma accept_span_insert_saved:forall s0 m c,c<256 ->accept_span_saved s0 m ->accept_span_saved s0 (byte_set_insert m (accept_span_table s0) c).
Proof. intros;apply (accept_table_preserves_saved s0 m _ (byte_set_insert_frame m (accept_span_table s0) c H) H0). Qed.
