(* Shared path-input protection and descending32-byte strlen call frame. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_memory i386_byte_fill i386_strings i386_span_transport i386_span_outer.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition path_window s0:=msub 32 (s0 R_ESP) 32.
Definition path_memory_frame s0 m:=memory_region_frame (s0 V_MEM32) m (path_window s0) 32.
Definition path_protected s0 p n:=~overlap 32 (path_window s0) 48 p n.
Definition path_pre s0:=models x86typctx s0 /\(cdecl_arg s0<>0 ->forall k,nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k ->path_protected s0 (cdecl_arg s0+k) 4).
Definition path_m1 s0:=setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) (s0 R_EBX).
Definition path_m2 s0 pic:=setmem 32 LittleE 4 (path_m1 s0) (msub 32 (s0 R_ESP) 8) pic.
Definition path_m3 s0 pic:=setmem 32 LittleE 4 (path_m2 s0 pic) (msub 32 (s0 R_ESP) 28) (cdecl_arg s0).
Definition path_m4 s0 pic ret:=setmem 32 LittleE 4 (path_m3 s0 pic) (msub 32 (s0 R_ESP) 32) ret.
Lemma path_stack_store_frame:forall s0 m d v,4<=d ->d<=32 ->path_memory_frame s0 m ->path_memory_frame s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) v).
Proof.
 intros s0 m d v LO HI OLD;unfold path_memory_frame in *.
 assert (ADDR:msub 32 (s0 R_ESP) d=(path_window s0+(32-d)) mod 2^32).
 { unfold path_window.
   assert (T:msub 32 (s0 R_ESP) 32=msub 32 (msub 32 (s0 R_ESP) d) (32-d)).
   { rewrite <-msub_add_distr;f_equal;clear - HI;lia. }
   rewrite T,msub_add,N.mod_small by apply msub_lt;reflexivity. }
 rewrite ADDR,setmem_mod_l;apply byte_fill_frame_store;[clear - LO HI;lia|exact OLD].
Qed.
Lemma path_m2_frame:forall s0 pic,path_memory_frame s0 (path_m2 s0 pic).
Proof. intros;unfold path_m2,path_m1;do 2 (apply path_stack_store_frame;[clear;lia|clear;lia|]);intros a n NO;reflexivity. Qed.
Lemma path_m3_frame:forall s0 pic,path_memory_frame s0 (path_m3 s0 pic).
Proof. intros;unfold path_m3;apply path_stack_store_frame;[clear;lia|clear;lia|apply path_m2_frame]. Qed.
Lemma path_m4_frame:forall s0 pic ret,path_memory_frame s0 (path_m4 s0 pic ret).
Proof. intros;unfold path_m4;apply path_stack_store_frame;[clear;lia|clear;lia|apply path_m3_frame]. Qed.
Lemma path_above_read:forall s0 m off,path_memory_frame s0 m ->off<=12 ->
 getmem 32 LittleE 4 m (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof. intros;apply H;apply span_outer_above_avoids;clear - H0;lia. Qed.
Lemma path_m2_saved:forall s0 pic,models x86typctx s0 ->getmem 32 LittleE 4 (path_m2 s0 pic) (msub 32 (s0 R_ESP) 4)=s0 R_EBX.
Proof.
 intros s0 pic MDL;unfold path_m2,path_m1;rewrite deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;apply MDL;reflexivity.
Qed.
Lemma path_m4_saved:forall s0 pic ret,models x86typctx s0 ->getmem 32 LittleE 4 (path_m4 s0 pic ret) (msub 32 (s0 R_ESP) 4)=s0 R_EBX.
Proof.
 intros s0 pic ret MDL;unfold path_m4,path_m3;rewrite !deep_saved_word_frame by (clear;lia);apply path_m2_saved;exact MDL.
Qed.
Lemma path_argument_restore:forall s0 pic,
 setmem 32 LittleE 4 (path_m3 s0 pic) (4+s0 R_ESP) (cdecl_arg s0)=path_m3 s0 pic.
Proof.
 intros s0 pic;pose proof (path_above_read s0 (path_m3 s0 pic) 4 (path_m3_frame s0 pic) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (path_m3 s0 pic) (4+s0 R_ESP)=cdecl_arg s0) in ARG.
 rewrite <-ARG;apply setmem_getmem.
Qed.
Lemma path_protected_slot:forall s0 p n d,path_protected s0 p n ->d<=32 ->~overlap 32 (msub 32 (s0 R_ESP) d) 4 p n.
Proof.
 intros s0 p n d NO D;eapply noverlap_shrink;[|exact NO];unfold path_window;rewrite stack_depth_difference,msub_sub by exact D;rewrite N.mod_small by (clear - D;lia);clear - D;lia.
Qed.
Lemma path_protected_above:forall s0 p n off,path_protected s0 p n ->off<=12 ->~overlap 32 (off+s0 R_ESP) 4 p n.
Proof.
 intros s0 p n off NO OFF;eapply noverlap_shrink;[|exact NO];unfold path_window;rewrite (N.add_comm off (s0 R_ESP)),msub_msub_distr,add_msub_l,mp2_add_l;rewrite N.mod_small by (clear - OFF;lia);clear - OFF;lia.
Qed.
Lemma path_input_reads:forall s0 m,path_pre s0 ->cdecl_arg s0<>0 ->path_memory_frame s0 m ->span_prefix_reads (s0 V_MEM32) m (cdecl_arg s0).
Proof.
 intros s0 m PRE NZ FRAME k PREFIX;apply FRAME.
 pose proof ((proj2 PRE) NZ k PREFIX) as NO.
 assert (SAFE:~overlap 32 (path_window s0) 32 (cdecl_arg s0+k) 4).
 { eapply noverlap_shrink;[|exact NO];rewrite msub_diag;clear;lia. }
 apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;exact SAFE];rewrite msub_diag;clear;lia.
Qed.
Lemma path_original_first:forall s0 m n,path_pre s0 ->cdecl_arg s0<>0 ->path_memory_frame s0 m ->
 first_nul m (cdecl_arg s0) n ->first_nul (s0 V_MEM32) (cdecl_arg s0) n.
Proof.
 intros s0 m n PRE NZ FRAME [BOUND [PREFIX ZERO]];pose proof (path_input_reads s0 m PRE NZ FRAME) as READ.
 pose proof (span_prefix_transport_back _ _ _ n READ PREFIX) as ORIG;split;[exact BOUND|];split;[exact ORIG|];rewrite (READ n ORIG) in ZERO;exact ZERO.
Qed.
