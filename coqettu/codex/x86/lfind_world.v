(* Original search inputs and caller words preserved across its stack stores. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_memory i386_stack4 i386_deep_stack i386_span_outer.
From Picinae.coqettu.codex.x86 Require Import i386_array_search lsearch_memory lfind_memory lfind_initial.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition lfind_pre s0:=models x86typctx s0 /\
 ~overlap 32 (lfind_window s0) 72 (linear_count_pointer s0) 4 /\
 (0<linear_count s0 ->(forall j,j<linear_width s0 ->~overlap 32 (lfind_window s0) 72 (cdecl_arg s0+j) 1) /\
 (forall i j,i<linear_count s0 ->j<linear_width s0 ->~overlap 32 (lfind_window s0) 72 (linear_element s0 i+j) 1)).
Definition lfind_saved s0 m:=
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_EBP /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 8)=s0 R_EDI /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 12)=s0 R_ESI /\
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 16)=s0 R_EBX.
Definition lfind_arguments s0 m:=
 getmem 32 LittleE 4 m (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP) /\
 getmem 32 LittleE 4 m (4+s0 R_ESP)=cdecl_arg s0 /\
 getmem 32 LittleE 4 m (8+s0 R_ESP)=binary_arg2 s0 /\
 getmem 32 LittleE 4 m (12+s0 R_ESP)=linear_count_pointer s0 /\
 getmem 32 LittleE 4 m (16+s0 R_ESP)=linear_width s0 /\
 getmem 32 LittleE 4 m (20+s0 R_ESP)=linear_comparator s0.
Definition lfind_world s0 m:=lfind_saved s0 m /\lfind_arguments s0 m /\
 getmem 32 LittleE 4 m (linear_count_pointer s0)=linear_count s0 /\(0<linear_count s0 ->linear_original_data s0 m).
Definition lfind_callback_protected s0 old new:=
 (forall d,d<=36 ->getmem 32 LittleE 4 new (msub 32 (s0 R_ESP) d)=getmem 32 LittleE 4 old (msub 32 (s0 R_ESP) d)) /\
 (forall off,off<=20 ->getmem 32 LittleE 4 new (off+s0 R_ESP)=getmem 32 LittleE 4 old (off+s0 R_ESP)) /\
 getmem 32 LittleE 4 new (linear_count_pointer s0)=getmem 32 LittleE 4 old (linear_count_pointer s0).
Lemma lfind_stack_subregion:forall s0 d,4<=d ->d<=48 ->
 msub 32 (msub 32 (s0 R_ESP) d) (lfind_window s0)+4<=72.
Proof.
 intros s0 d LO HI;unfold lfind_window;rewrite stack_depth_difference,msub_sub by exact HI.
 rewrite N.mod_small by (clear - HI;lia);clear - LO HI;lia.
Qed.
Lemma lfind_stack_read:forall s0 m d value p n,4<=d ->d<=48 ->~overlap 32 (lfind_window s0) 72 p n ->
 getmem 32 LittleE n (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) value) p=getmem 32 LittleE n m p.
Proof.
 intros s0 m d value p n LO HI NO;apply getmem_noverlap;apply noverlap_symmetry.
 eapply noverlap_shrink with (a1:=lfind_window s0) (len1:=72);[apply lfind_stack_subregion;assumption|exact NO].
Qed.
Lemma lfind_stack_above:forall m sp d off v,4<=d ->d<=48 ->off<=20 ->
 getmem 32 LittleE 4 (setmem 32 LittleE 4 m (msub 32 sp d) v) (off+sp)=getmem 32 LittleE 4 m (off+sp).
Proof.
 intros m sp d off v LO HI OFF;apply getmem_noverlap;apply noverlap_symmetry.
 eapply noverlap_shrink with (a1:=msub 32 sp d) (len1:=d);[rewrite msub_diag;clear - LO;lia|apply span_outer_above_avoids;clear - LO HI OFF;lia].
Qed.
Lemma lfind_stack_store_world:forall s0 m d value,lfind_pre s0 ->20<=d ->d<=48 ->lfind_world s0 m ->
 lfind_world s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) value).
Proof.
 intros s0 m d value PRE LO HI (SAVED & ARGS & COUNT & DATA);destruct PRE as (MDL & CS & SAFE).
 split.
 - unfold lfind_saved in *;rewrite !deep_saved_word_frame by (clear - LO HI;lia);exact SAVED.
 - split.
   + unfold lfind_arguments in *;pose proof (lfind_stack_above m (s0 R_ESP) d 0 value ltac:(clear - LO;lia) ltac:(clear - HI;lia) ltac:(clear;lia)) as RA.
     rewrite N.add_0_l in RA;rewrite RA;rewrite !lfind_stack_above by (clear - LO HI;lia);exact ARGS.
   + split.
     * rewrite lfind_stack_read by (first[exact CS|clear - LO HI;lia]);exact COUNT.
     * intro POS;destruct(SAFE POS)as[KS AS];destruct(DATA POS)as[KD AD];split.
       -- intros j J;rewrite lfind_stack_read by (first[apply KS;exact J|clear - LO HI;lia]);apply KD;exact J.
       -- intros i j I J;rewrite lfind_stack_read by (first[apply AS;assumption|clear - LO HI;lia]);apply AD;assumption.
Qed.
Lemma lfind_callback_world:forall s0 old new,lfind_world s0 old ->lfind_callback_protected s0 old new ->linear_original_data s0 new ->lfind_world s0 new.
Proof.
 intros s0 old new (SAVED & ARGS & COUNT & DATA) (BELOW & ABOVE & CN) NEWDATA;split.
 - unfold lfind_saved in *;rewrite !BELOW by (clear;lia);exact SAVED.
 - split.
   + unfold lfind_arguments in *;pose proof (ABOVE 0 ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA;rewrite !ABOVE by (clear;lia);exact ARGS.
   + rewrite CN;split;[exact COUNT|intro POS;exact NEWDATA].
Qed.
Lemma lfind_seed_frame:forall s0,lfind_memory_frame s0 (lfind_seed s0).
Proof.
 intro;unfold lfind_seed,lfind_save4,lfind_save3,lfind_save2,lfind_save1.
 do 4 (apply lfind_stack_store_frame;[clear;lia|clear;lia|]);intros a n NO;reflexivity.
Qed.
Lemma lfind_seed_above:forall s0 off,off<=20 ->
 getmem 32 LittleE 4 (lfind_seed s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 off OFF;unfold lfind_seed,lfind_save4,lfind_save3,lfind_save2,lfind_save1.
 rewrite !lfind_stack_above by (clear - OFF;lia);reflexivity.
Qed.
Lemma lfind_seed_world:forall s0,lfind_pre s0 ->lfind_world s0 (lfind_seed s0).
Proof.
 intros s0 PRE;pose proof (proj1 PRE) as MDL;destruct (proj2 PRE) as (CS & SAFE).
 pose proof (lfind_seed_frame s0) as FRAME.
 split.
 - unfold lfind_saved,lfind_seed,lfind_save4,lfind_save3,lfind_save2,lfind_save1.
   repeat split;rewrite ?deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;first[apply MDL;reflexivity|clear;lia].
 - split.
   + unfold lfind_arguments.
     pose proof (lfind_seed_above s0 0 ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA.
     rewrite !lfind_seed_above by (clear;lia);repeat split;reflexivity.
   + split.
     * rewrite (FRAME _ _ CS);reflexivity.
     * intro POS;destruct(SAFE POS)as[KS AS];split;[intros j J;apply FRAME;apply KS;exact J|intros i j I J;apply FRAME;apply AS;assumption].
Qed.
