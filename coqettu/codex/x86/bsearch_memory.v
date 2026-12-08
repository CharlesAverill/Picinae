(* Original search inputs, local writes and protected parent stack words. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_byte_fill i386_span_outer.
From Picinae.coqettu.codex.x86 Require Import i386_array_search.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition search_count s0:=getmem 32 LittleE 4 (s0 V_MEM32) (12+s0 R_ESP).
Definition search_width s0:=getmem 32 LittleE 4 (s0 V_MEM32) (16+s0 R_ESP).
Definition search_comparator s0:=getmem 32 LittleE 4 (s0 V_MEM32) (20+s0 R_ESP).
Definition search_element s0 i:=array_element (binary_arg2 s0) (search_width s0) i.
Definition bsearch_window s0:=msub 32 (s0 R_ESP) 48.
Definition bsearch_memory_frame s0 m:=memory_region_frame (s0 V_MEM32) m (bsearch_window s0) 72.
Definition bsearch_avoids s0 p:=~overlap 32 (bsearch_window s0) 72 p 1.
Definition bsearch_data s0 m:=
 (forall j,j<search_width s0 ->getmem 32 LittleE 1 m (cdecl_arg s0+j)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j)) /\
 (forall i j,i<search_count s0 ->j<search_width s0 ->getmem 32 LittleE 1 m (search_element s0 i+j)=getmem 32 LittleE 1 (s0 V_MEM32) (search_element s0 i+j)).
Definition bsearch_pre s0:=models x86typctx s0 /\(0<search_count s0 ->
 (forall j,j<search_width s0 ->bsearch_avoids s0 (cdecl_arg s0+j)) /\
 (forall i j,i<search_count s0 ->j<search_width s0 ->bsearch_avoids s0 (search_element s0 i+j))).
Definition bsearch_m1 s0:=setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) (s0 R_EBP).
Definition bsearch_m2 s0:=setmem 32 LittleE 4 (bsearch_m1 s0) (msub 32 (s0 R_ESP) 8) (s0 R_EDI).
Definition bsearch_m3 s0:=setmem 32 LittleE 4 (bsearch_m2 s0) (msub 32 (s0 R_ESP) 12) (s0 R_ESI).
Definition bsearch_m4 s0:=setmem 32 LittleE 4 (bsearch_m3 s0) (msub 32 (s0 R_ESP) 16) (s0 R_EBX).
Definition bsearch_saved s0 m:=
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_EBP /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 8)=s0 R_EDI /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 12)=s0 R_ESI /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 16)=s0 R_EBX.
Lemma bsearch_count_bound:forall s0,search_count s0<2^32.
Proof. intro;unfold search_count;apply getmem_bound. Qed.
Lemma bsearch_stack_store_frame:forall s0 m d v,4<=d ->d<=48 ->bsearch_memory_frame s0 m ->
 bsearch_memory_frame s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) v).
Proof.
 intros s0 m d v LO HI FRAME;unfold bsearch_memory_frame in *.
 assert (ADDR:msub 32 (s0 R_ESP) d=(bsearch_window s0+(48-d)) mod 2^32).
 { unfold bsearch_window;replace 48 with (d+(48-d)) at 1 by (clear - HI;lia);rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt;reflexivity. }
 rewrite ADDR,setmem_mod_l;apply byte_fill_frame_store;[clear - LO HI;lia|exact FRAME].
Qed.
Lemma bsearch_initial_frame:forall s0,bsearch_memory_frame s0 (bsearch_m4 s0).
Proof.
 intro;unfold bsearch_m4,bsearch_m3,bsearch_m2,bsearch_m1.
 do 4 (apply bsearch_stack_store_frame;[clear;lia|clear;lia|]);intros a n NO;reflexivity.
Qed.
Lemma bsearch_frame_data:forall s0 m,bsearch_pre s0 ->0<search_count s0 ->bsearch_memory_frame s0 m ->bsearch_data s0 m.
Proof.
 intros s0 m PRE POS FRAME;destruct ((proj2 PRE) POS) as [KEY ARRAY];split.
 - intros j J;apply FRAME;apply KEY;exact J.
 - intros i j I J;apply FRAME;apply ARRAY;assumption.
Qed.
Lemma bsearch_stack_store_above:forall m sp d off v,4<=d ->d<=48 ->off<=20 ->
 getmem 32 LittleE 4 (setmem 32 LittleE 4 m (msub 32 sp d) v) (off+sp)=getmem 32 LittleE 4 m (off+sp).
Proof.
 intros m sp d off v LO HI OFF;apply getmem_noverlap;apply noverlap_symmetry.
 eapply noverlap_shrink with (a1:=msub 32 sp d) (len1:=d);[rewrite msub_diag;clear - LO;lia|apply (span_outer_above_avoids sp d off);clear - LO HI OFF;lia].
Qed.
Lemma bsearch_initial_above:forall s0 off,off<=20 ->getmem 32 LittleE 4 (bsearch_m4 s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 off OFF;unfold bsearch_m4,bsearch_m3,bsearch_m2,bsearch_m1;do 4 (rewrite bsearch_stack_store_above by (clear - OFF;lia));reflexivity.
Qed.
Lemma bsearch_initial_saved:forall s0,models x86typctx s0 ->bsearch_saved s0 (bsearch_m4 s0).
Proof.
 intros s0 MDL;unfold bsearch_saved,bsearch_m4,bsearch_m3,bsearch_m2,bsearch_m1.
 repeat split;rewrite ?deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply MDL;reflexivity.
Qed.
