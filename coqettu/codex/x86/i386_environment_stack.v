(* Nested stack writes, enclosing memory frame and original saved registers. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_memory.
From Picinae.coqettu.codex.x86 Require Import i386_environment_frame.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma environment_separated_difference:forall x y,x<=96 ->y<=96 ->(x+4<=y \/y+4<=x) ->4<=msub 32 x y.
Proof.
 intros x y X Y SEP;destruct (N.le_ge_cases y x) as [LE|GE].
 - rewrite msub_sub by exact LE;rewrite N.mod_small by lia;lia.
 - unfold msub;rewrite (N.mod_small y (2^32)) by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma environment_saved_word_frame:forall m sp value saved read,saved<=96 ->read<=96 ->(saved+4<=read \/read+4<=saved) ->
 getmem 32 LittleE 4 (setmem 32 LittleE 4 m (msub 32 sp saved) value) (msub 32 sp read)=getmem 32 LittleE 4 m (msub 32 sp read).
Proof.
 intros m sp value saved read S R SEP;apply getmem_frame;left;rewrite stack_depth_difference;
 apply environment_separated_difference;first[assumption|tauto].
Qed.
Definition environment_saved4 s0 m:=
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_EBP /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 8)=s0 R_EDI /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 12)=s0 R_ESI /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 16)=s0 R_EBX.
Definition environment_caller_frame s0 depth s:=environment_memory_frame s0 (s V_MEM32) /\
 environment_saved4 s0 (s V_MEM32) /\s R_ESP=msub 32 (s0 R_ESP) depth /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE.
Lemma environment_save4_initial:forall s0,models x86typctx s0 ->environment_saved4 s0 (save4_registers s0).
Proof.
 intros s0 MDL;unfold environment_saved4;change (save4_registers s0) with (save4_memory s0 None).
 repeat split;first[apply save4_load_bp|apply save4_load_di|apply save4_load_si|apply save4_load_bx];apply MDL;reflexivity.
Qed.
Lemma environment_store_saved4:forall s0 m depth value,20<=depth ->depth<=96 ->environment_saved4 s0 m ->
 environment_saved4 s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth) value).
Proof.
 intros s0 m depth value LO HI OLD;unfold environment_saved4 in *;
 rewrite !environment_saved_word_frame by (clear - LO HI;lia);exact OLD.
Qed.
Lemma environment_above_avoids:forall s0 off,off<=12 ->
 ~overlap 32 (environment_window s0) 96 (off+s0 R_ESP) 4.
Proof.
 intros s0 off OFF;apply sep_noverlap.
 - left;unfold environment_window.
   rewrite (N.add_comm off (s0 R_ESP)),msub_msub_distr,add_msub_l,mp2_add_l.
   rewrite N.mod_small by lia;lia.
 - left;unfold environment_window;rewrite <-msub_add_distr.
   replace (96+(off+s0 R_ESP)) with (s0 R_ESP+(96+off)) by (clear;lia).
   rewrite msub_add_distr,msub_diag,msub_0_l.
   rewrite (N.mod_small (96+off) (2^32)) by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma environment_above_read:forall s0 m off,environment_memory_frame s0 m ->off<=12 ->
 getmem 32 LittleE 4 m (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof. intros s0 m off FRAME OFF;apply FRAME;apply environment_above_avoids;exact OFF. Qed.
