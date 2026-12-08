(* Enclosing actual-call frame and original input stability for string spans. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_stack4 i386_memory i386_byte_fill i386_binary_call i386_strings.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition span_window s0:=msub 32 (s0 R_ESP) 112.
Definition span_table s0:=msub 32 (s0 R_ESP) 44.
Definition span_memory_frame s0 m:=memory_region_frame (s0 V_MEM32) m (span_window s0) 112.
Definition span_input_avoids s0 p len:=~overlap 32 (span_window s0) 112 p len.
Definition span_pre s0:=models x86typctx s0 /\s0 R_DF=0 /\
 (forall k,nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k ->span_input_avoids s0 (cdecl_arg s0+k) 4) /\
 (forall r,nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r ->span_input_avoids s0 (binary_arg2 s0+r) 1).
Definition span_saved s0 m:=getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_ESI /\getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 8)=s0 R_EBX.
Definition span_frame s0 depth s:=span_memory_frame s0 (s V_MEM32) /\span_saved s0 (s V_MEM32) /\
 s R_ESP=msub 32 (s0 R_ESP) depth /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition span_m1 s0:=setmem 32 LittleE 4 (setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) (s0 R_ESI)) (msub 32 (s0 R_ESP) 8) (s0 R_EBX).
Definition span_m2 s0:=setmem 32 LittleE 4 (span_m1 s0) (msub 32 (s0 R_ESP) 12) 0x3f447.
Lemma span_stack_store_frame:forall s0 m depth value,4<=depth ->depth<=112 ->span_memory_frame s0 m ->
 span_memory_frame s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth) value).
Proof.
 intros s0 m depth value LO HI OLD;unfold span_memory_frame in *.
 assert (ADDR:msub 32 (s0 R_ESP) depth=(span_window s0+(112-depth)) mod 2^32).
 { unfold span_window;replace 112 with (depth+(112-depth)) at 1 by (clear - HI;lia).
   rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt;reflexivity. }
 rewrite ADDR,setmem_mod_l;apply byte_fill_frame_store;[clear - LO HI;lia|exact OLD].
Qed.
Lemma span_separated_difference:forall x y,x<=128 ->y<=128 ->(x+4<=y \/y+4<=x) ->4<=msub 32 x y.
Proof.
 intros x y X Y SEP;destruct (N.le_ge_cases y x) as [LE|GE].
 - rewrite msub_sub by exact LE;rewrite N.mod_small by (clear - X Y;lia);clear - SEP LE;lia.
 - unfold msub;rewrite (N.mod_small y (2^32)) by (clear - Y;lia);rewrite N.mod_small by (clear - X Y SEP GE;lia);clear - X Y SEP GE;lia.
Qed.
Lemma span_saved_word_frame:forall m sp value saved read,saved<=128 ->read<=128 ->(saved+4<=read \/read+4<=saved) ->
 getmem 32 LittleE 4 (setmem 32 LittleE 4 m (msub 32 sp saved) value) (msub 32 sp read)=getmem 32 LittleE 4 m (msub 32 sp read).
Proof.
 intros m sp value saved read S R SEP;apply getmem_frame;left;rewrite stack_depth_difference;apply span_separated_difference;first[assumption|tauto].
Qed.
Lemma span_store_saved:forall s0 m depth value,12<=depth ->depth<=112 ->span_saved s0 m ->span_saved s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth) value).
Proof.
 intros s0 m depth value LO HI OLD;unfold span_saved in *;rewrite !span_saved_word_frame by (clear - LO HI;lia);exact OLD.
Qed.
Lemma span_initial_frame:forall s0,span_memory_frame s0 (span_m1 s0).
Proof.
 intro s0;unfold span_m1;repeat (apply span_stack_store_frame;[clear;lia|clear;lia|]);intros a len NO;reflexivity.
Qed.
Lemma span_initial_saved:forall s0,models x86typctx s0 ->span_saved s0 (span_m1 s0).
Proof.
 intros s0 MDL;unfold span_saved,span_m1;rewrite deep_saved_word_frame by (clear;lia).
 rewrite !getmem_setmem by (clear;lia);split;apply N.mod_small;apply MDL;reflexivity.
Qed.
Lemma span_above_avoids:forall s0 off,off<=12 ->span_input_avoids s0 (off+s0 R_ESP) 4.
Proof.
 intros s0 off OFF;apply sep_noverlap.
 - left;unfold span_window;rewrite (N.add_comm off (s0 R_ESP)),msub_msub_distr,add_msub_l,mp2_add_l;rewrite N.mod_small by (clear - OFF;lia);clear - OFF;lia.
 - left;unfold span_window;rewrite <-msub_add_distr.
   replace (112+(off+s0 R_ESP)) with (s0 R_ESP+(112+off)) by (clear;lia).
   rewrite msub_add_distr,msub_diag,msub_0_l;rewrite (N.mod_small (112+off) (2^32)) by (clear - OFF;lia);rewrite N.mod_small by (clear - OFF;lia);clear - OFF;lia.
Qed.
Lemma span_above_read:forall s0 m off,span_memory_frame s0 m ->off<=12 ->
 getmem 32 LittleE 4 m (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof. intros s0 m off FRAME OFF;apply FRAME;apply span_above_avoids;exact OFF. Qed.
Lemma span_input_byte_avoids:forall s0 k,span_pre s0 ->nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k ->span_input_avoids s0 (cdecl_arg s0+k) 1.
Proof.
 intros s0 k (_ & DF & SAFE & _) PREFIX;apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;apply SAFE;exact PREFIX];rewrite msub_diag;clear;lia.
Qed.
Lemma span_input_prefix_back:forall s0 m k,span_pre s0 ->span_memory_frame s0 m ->nonzero_prefix m (cdecl_arg s0) k ->nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k.
Proof.
 intros s0 m k PRE FRAME PREFIX;unfold nonzero_prefix in *;eapply conditional_prefix_transfer;[|exact PREFIX].
 intros j J;apply FRAME;apply span_input_byte_avoids;assumption.
Qed.
Lemma span_reject_prefix_back:forall s0 m r,span_pre s0 ->span_memory_frame s0 m ->nonzero_prefix m (binary_arg2 s0) r ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r.
Proof.
 intros s0 m r (_ & DF & SAFE & REJECT) FRAME PREFIX;unfold nonzero_prefix in *;eapply conditional_prefix_transfer;[|exact PREFIX].
 intros j J;apply FRAME;apply REJECT;exact J.
Qed.
Lemma span_input_read:forall s0 m k,span_pre s0 ->span_memory_frame s0 m ->nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k ->
 getmem 32 LittleE 1 m (cdecl_arg s0+k)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k).
Proof. intros s0 m k PRE FRAME PREFIX;apply FRAME;apply span_input_byte_avoids;assumption. Qed.
Lemma span_reject_read:forall s0 m r,span_pre s0 ->span_memory_frame s0 m ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r ->
 getmem 32 LittleE 1 m (binary_arg2 s0+r)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+r).
Proof. intros s0 m r (_ & DF & SAFE & REJECT) FRAME PREFIX;apply FRAME;apply REJECT;exact PREFIX. Qed.
Lemma span_table_subregion:forall s0,msub 32 (span_table s0) (span_window s0)+32<=112.
Proof. intro s0;unfold span_table,span_window;rewrite stack_depth_difference;vm_compute;discriminate. Qed.
Lemma span_table_insert_frame:forall s0 m c,c<256 ->span_memory_frame s0 m ->span_memory_frame s0 (byte_set_insert m (span_table s0) c).
Proof.
 intros s0 m c C FRAME a len NO;rewrite (byte_set_insert_frame m (span_table s0) c C a len).
 - apply FRAME;exact NO.
 - eapply noverlap_shrink;[apply span_table_subregion|exact NO].
Qed.
Lemma span_table_insert_saved:forall s0 m c,c<256 ->span_saved s0 m ->span_saved s0 (byte_set_insert m (span_table s0) c).
Proof.
 intros s0 m c C SAVED;unfold byte_set_insert,span_table.
 assert (ADDR:(msub 32 (s0 R_ESP) 44+4*byte_set_index c) mod 2^32=msub 32 (s0 R_ESP) (44-4*byte_set_index c)).
 { pose proof (byte_set_index_bound c C) as INDEX.
   replace 44 with ((44-4*byte_set_index c)+4*byte_set_index c) at 1 by (clear - INDEX;lia).
   rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt;reflexivity. }
 rewrite <-(setmem_mod_l 32 LittleE 4 _ _ _),ADDR;apply span_store_saved;try exact SAVED;pose proof (byte_set_index_bound c C);clear - H;lia.
Qed.
