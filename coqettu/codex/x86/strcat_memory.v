(* Exact two saves/PIC/strlen and reused strcpy call slots. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_stack4 i386_binary_call i386_memory i386_strings i386_span_transport i386_span_stack i386_byte_copy i386_copy_call i386_string_copy.
From Picinae.coqettu.codex.x86 Require Import i386_append_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strcat_m1 s0:=setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) (s0 R_ESI).
Definition strcat_m2 s0:=setmem 32 LittleE 4 (strcat_m1 s0) (msub 32 (s0 R_ESP) 8) (s0 R_EBX).
Definition strcat_m3 s0:=setmem 32 LittleE 4 (strcat_m2 s0) (msub 32 (s0 R_ESP) 12) 0x76035.
Definition strcat_m4 s0:=setmem 32 LittleE 4 (strcat_m3 s0) (msub 32 (s0 R_ESP) 28) (cdecl_arg s0).
Definition strcat_m5 s0:=setmem 32 LittleE 4 (strcat_m4 s0) (msub 32 (s0 R_ESP) 32) 0x76048.
Definition strcat_tail s0 d:=(cdecl_arg s0+d) mod 2^32.
Definition strcat_copy_m1 s0:=setmem 32 LittleE 4 (strcat_m5 s0) (msub 32 (s0 R_ESP) 24) (binary_arg2 s0).
Definition strcat_copy_m2 s0 d:=setmem 32 LittleE 4 (strcat_copy_m1 s0) (msub 32 (s0 R_ESP) 28) (strcat_tail s0 d).
Definition strcat_copy_m3 s0 d:=setmem 32 LittleE 4 (strcat_copy_m2 s0 d) (msub 32 (s0 R_ESP) 32) 0x76056.
Definition strcat_copy_seed s0 d:=setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4 (strcat_copy_m3 s0 d) (msub 32 (s0 R_ESP) 56) (binary_arg2 s0))
 (msub 32 (s0 R_ESP) 60) (strcat_tail s0 d))
 (msub 32 (s0 R_ESP) 64) 0x76092)
 (msub 32 (s0 R_ESP) 68) (cdecl_arg s0))
 (msub 32 (s0 R_ESP) 72) 0xb4f9c.
Definition strcat_endmem s0 d k:=append_endmem s0 d k (strcat_copy_seed s0 d).
Definition strcat_frame s0 m depth s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\s R_ESI=cdecl_arg s0 /\s R_EBX=0xb4f9c /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Lemma strcat_m3_frame:forall s0,append_frame s0 (strcat_m3 s0).
Proof.
 intro;unfold strcat_m3,strcat_m2,strcat_m1;repeat (apply append_store_frame;[clear;lia|clear;lia|]);intros a n NO;reflexivity.
Qed.
Lemma strcat_m5_frame:forall s0,append_frame s0 (strcat_m5 s0).
Proof. intro;unfold strcat_m5,strcat_m4;do 2 (apply append_store_frame;[clear;lia|clear;lia|]);apply strcat_m3_frame. Qed.
Lemma strcat_copy_frame:forall s0 d,append_frame s0 (strcat_copy_m3 s0 d).
Proof. intros;unfold strcat_copy_m3,strcat_copy_m2,strcat_copy_m1;do 3 (apply append_store_frame;[clear;lia|clear;lia|]);apply strcat_m5_frame. Qed.
Lemma strcat_seed_frame:forall s0 d,append_frame s0 (strcat_copy_seed s0 d).
Proof. intros;unfold strcat_copy_seed;do 5 (apply append_store_frame;[clear;lia|clear;lia|]);apply strcat_copy_frame. Qed.
Lemma strcat_m5_saved:forall s0,models x86typctx s0 ->append_saved s0 (strcat_m5 s0).
Proof.
 intros s0 MDL;unfold append_saved,strcat_m5,strcat_m4,strcat_m3,strcat_m2,strcat_m1;split;rewrite !deep_saved_word_frame by (clear;lia);
 rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply MDL;reflexivity.
Qed.
Lemma strcat_seed_saved:forall s0 d,models x86typctx s0 ->append_saved s0 (strcat_copy_seed s0 d).
Proof.
 intros s0 d MDL;pose proof (strcat_m5_saved s0 MDL) as SAVED;unfold append_saved in *.
 unfold strcat_copy_seed,strcat_copy_m3,strcat_copy_m2,strcat_copy_m1;split;rewrite !span_saved_word_frame by (clear;lia);tauto.
Qed.
Lemma strcat_length_arg:forall s0 sc,strcat_frame s0 (strcat_m5 s0) 32 sc ->cdecl_arg sc=cdecl_arg s0.
Proof.
 intros s0 sc (MEM & SP & SI & BX & DI & BP & RD & WR & DF);unfold cdecl_arg at 1;rewrite MEM,SP;psimpl.
 unfold strcat_m5,strcat_m4;rewrite deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;unfold cdecl_arg;apply getmem_bound.
Qed.
Lemma strcat_copy_args:forall s0 d sc,strcat_frame s0 (strcat_copy_m3 s0 d) 32 sc ->
 cdecl_arg sc=strcat_tail s0 d /\binary_arg2 sc=binary_arg2 s0.
Proof.
 intros s0 d sc (MEM & SP & SI & BX & DI & BP & RD & WR & DF);unfold cdecl_arg at 1;unfold binary_arg2 at 1;rewrite MEM,SP;psimpl.
 unfold strcat_copy_m3,strcat_copy_m2,strcat_copy_m1;split;rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small.
 - unfold strcat_tail;apply N.mod_lt;discriminate.
 - unfold binary_arg2;apply getmem_bound.
Qed.
Lemma strcat_copy_pre:forall s0 d sc,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->models x86typctx sc ->
 strcat_frame s0 (strcat_copy_m3 s0 d) 32 sc ->strcpy_pre sc.
Proof.
 intros s0 d sc PRE FIRST MDL F;pose proof (strcat_copy_args s0 d sc F) as [P Q].
 pose proof (append_source_reads s0 d (strcat_copy_m3 s0 d) PRE FIRST (strcat_copy_frame s0 d)) as READ.
 split;[exact MDL|];intros k PREFIX;rewrite Q,(proj1 F) in PREFIX.
 pose proof (span_prefix_transport_back _ _ _ k READ PREFIX) as ORIG.
 destruct ((proj2 (proj2 PRE)) d k FIRST ORIG) as (DEST & SOURCE & DIS).
 rewrite P,Q,(proj1 (proj2 F));psimpl;unfold strcat_tail;rewrite overlap_mod_r;replace (1+k) with (k+1) by (clear;lia);split;[|split].
 - eapply noverlap_shrink;[|apply (noverlap_index_r 32 _ _ _ _ d (k+1) DEST);clear;lia].
   rewrite msub_diag;clear;lia.
 - eapply noverlap_shrink;[|exact SOURCE];rewrite msub_diag;clear;lia.
 - rewrite overlap_mod_l;exact DIS.
Qed.
