(* Six original environment words, exact writes and saved return-word protection. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_byte_fill.
From Picinae.coqettu.codex.x86 Require Import i386_nonlocal.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition setjmp_pre s0:=models x86typctx s0 /\~overlap 32 (cdecl_arg s0) 24 (s0 R_ESP) 4.
Definition setjmp_m1 s0:=setmem 32 LittleE 4 (s0 V_MEM32) (cdecl_arg s0) (s0 R_EBX).
Definition setjmp_m2 s0:=setmem 32 LittleE 4 (setjmp_m1 s0) (cdecl_arg s0+4) (s0 R_ESI).
Definition setjmp_m3 s0:=setmem 32 LittleE 4 (setjmp_m2 s0) (cdecl_arg s0+8) (s0 R_EDI).
Definition setjmp_m4 s0:=setmem 32 LittleE 4 (setjmp_m3 s0) (cdecl_arg s0+12) (s0 R_EBP).
Definition setjmp_m5 s0:=setmem 32 LittleE 4 (setjmp_m4 s0) (cdecl_arg s0+16) ((s0 R_ESP+4) mod 2^32).
Definition setjmp_memory s0:=setmem 32 LittleE 4 (setjmp_m5 s0) (cdecl_arg s0+20) (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Definition setjmp_reference s0:=s0[V_MEM32:=setjmp_memory s0].
Definition setjmp_frame s0 m:=memory_region_frame (s0 V_MEM32) m (cdecl_arg s0) 24.
Lemma setjmp_store_frame:forall s0 m off value,off+4<=24 ->setjmp_frame s0 m ->setjmp_frame s0 (setmem 32 LittleE 4 m (cdecl_arg s0+off) value).
Proof. intros;unfold setjmp_frame in *;apply byte_fill_frame_store;[exact H|exact H0]. Qed.
Lemma setjmp_m1_frame:forall s0,setjmp_frame s0 (setjmp_m1 s0).
Proof.
 intro;unfold setjmp_m1;replace (cdecl_arg s0) with (cdecl_arg s0+0) by (clear;lia).
 apply setjmp_store_frame;[clear;lia|intros a n NO;reflexivity].
Qed.
Lemma setjmp_m5_frame:forall s0,setjmp_frame s0 (setjmp_m5 s0).
Proof.
 intro;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2.
 do 4 (apply setjmp_store_frame;[clear;lia|]);apply setjmp_m1_frame.
Qed.
Lemma setjmp_memory_frame:forall s0,setjmp_frame s0 (setjmp_memory s0).
Proof. intro;unfold setjmp_memory;apply setjmp_store_frame;[clear;lia|apply setjmp_m5_frame]. Qed.
Lemma setjmp_m5_ra:forall s0,setjmp_pre s0 ->getmem 32 LittleE 4 (setjmp_m5 s0) (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof. intros s0 PRE;apply setjmp_m5_frame;exact (proj2 PRE). Qed.
Lemma setjmp_memory_ra:forall s0,setjmp_pre s0 ->getmem 32 LittleE 4 (setjmp_memory s0) (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof. intros s0 PRE;apply setjmp_memory_frame;exact (proj2 PRE). Qed.
Lemma jumpbuf_distinct_store:forall m p value i j,i<6 ->j<6 ->i<>j ->
 getmem 32 LittleE 4 (setmem 32 LittleE 4 m (p+4*i) value) (p+4*j)=getmem 32 LittleE 4 m (p+4*j).
Proof. intros;apply getmem_noverlap;apply distinct_wide_cells with (n:=6);first[clear;lia|assumption|congruence]. Qed.
Definition setjmp_contents s0 m:=
 jumpbuf_word m (cdecl_arg s0) 0=s0 R_EBX /\
 jumpbuf_word m (cdecl_arg s0) 1=s0 R_ESI /\
 jumpbuf_word m (cdecl_arg s0) 2=s0 R_EDI /\
 jumpbuf_word m (cdecl_arg s0) 3=s0 R_EBP /\
 jumpbuf_word m (cdecl_arg s0) 4=(s0 R_ESP+4) mod 2^32 /\
 jumpbuf_word m (cdecl_arg s0) 5=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Lemma setjmp_memory_contents:forall s0,models x86typctx s0 ->setjmp_contents s0 (setjmp_memory s0).
Proof.
 intros s0 MDL;unfold setjmp_contents,jumpbuf_word;cbv [N.mul Pos.mul Pos.add Pos.add_carry];rewrite ?N.add_0_r.
 repeat split.
 - unfold setjmp_memory,setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1.
   pose proof (jumpbuf_distinct_store (setjmp_m5 s0) (cdecl_arg s0) (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)) 5 0 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ5.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ5;rewrite ?N.add_0_r in READ5;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ5;rewrite READ5.
   pose proof (jumpbuf_distinct_store (setjmp_m4 s0) (cdecl_arg s0) ((s0 R_ESP+4) mod 2^32) 4 0 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ4.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ4;rewrite ?N.add_0_r in READ4;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ4;rewrite READ4.
   pose proof (jumpbuf_distinct_store (setjmp_m3 s0) (cdecl_arg s0) (s0 R_EBP) 3 0 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ3.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ3;rewrite ?N.add_0_r in READ3;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ3;rewrite READ3.
   pose proof (jumpbuf_distinct_store (setjmp_m2 s0) (cdecl_arg s0) (s0 R_EDI) 2 0 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ2.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ2;rewrite ?N.add_0_r in READ2;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ2;rewrite READ2.
   pose proof (jumpbuf_distinct_store (setjmp_m1 s0) (cdecl_arg s0) (s0 R_ESI) 1 0 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ1.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ1;rewrite ?N.add_0_r in READ1;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ1;rewrite READ1.
   rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply MDL;reflexivity.
 - unfold setjmp_memory,setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1.
   pose proof (jumpbuf_distinct_store (setjmp_m5 s0) (cdecl_arg s0) (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)) 5 1 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ5.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ5;rewrite ?N.add_0_r in READ5;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ5;rewrite READ5.
   pose proof (jumpbuf_distinct_store (setjmp_m4 s0) (cdecl_arg s0) ((s0 R_ESP+4) mod 2^32) 4 1 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ4.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ4;rewrite ?N.add_0_r in READ4;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ4;rewrite READ4.
   pose proof (jumpbuf_distinct_store (setjmp_m3 s0) (cdecl_arg s0) (s0 R_EBP) 3 1 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ3.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ3;rewrite ?N.add_0_r in READ3;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ3;rewrite READ3.
   pose proof (jumpbuf_distinct_store (setjmp_m2 s0) (cdecl_arg s0) (s0 R_EDI) 2 1 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ2.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ2;rewrite ?N.add_0_r in READ2;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ2;rewrite READ2.
   rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply MDL;reflexivity.
 - unfold setjmp_memory,setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1.
   pose proof (jumpbuf_distinct_store (setjmp_m5 s0) (cdecl_arg s0) (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)) 5 2 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ5.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ5;rewrite ?N.add_0_r in READ5;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ5;rewrite READ5.
   pose proof (jumpbuf_distinct_store (setjmp_m4 s0) (cdecl_arg s0) ((s0 R_ESP+4) mod 2^32) 4 2 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ4.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ4;rewrite ?N.add_0_r in READ4;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ4;rewrite READ4.
   pose proof (jumpbuf_distinct_store (setjmp_m3 s0) (cdecl_arg s0) (s0 R_EBP) 3 2 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ3.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ3;rewrite ?N.add_0_r in READ3;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ3;rewrite READ3.
   rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply MDL;reflexivity.
 - unfold setjmp_memory,setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1.
   pose proof (jumpbuf_distinct_store (setjmp_m5 s0) (cdecl_arg s0) (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)) 5 3 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ5.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ5;rewrite ?N.add_0_r in READ5;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ5;rewrite READ5.
   pose proof (jumpbuf_distinct_store (setjmp_m4 s0) (cdecl_arg s0) ((s0 R_ESP+4) mod 2^32) 4 3 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ4.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ4;rewrite ?N.add_0_r in READ4;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ4;rewrite READ4.
   rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply MDL;reflexivity.
 - unfold setjmp_memory,setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1.
   pose proof (jumpbuf_distinct_store (setjmp_m5 s0) (cdecl_arg s0) (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)) 5 4 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)) as READ5.
   cbv [N.mul Pos.mul Pos.add Pos.add_carry] in READ5;rewrite ?N.add_0_r in READ5;unfold setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1 in READ5;rewrite READ5.
   rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply N.mod_lt;discriminate.
 - unfold setjmp_memory,setjmp_m5,setjmp_m4,setjmp_m3,setjmp_m2,setjmp_m1.
   rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply getmem_bound.
Qed.
