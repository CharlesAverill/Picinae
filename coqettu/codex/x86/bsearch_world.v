(* Parent words and original data preserved across caller stores and callbacks. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_stack i386_stack4 i386_deep_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_array_search bsearch_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition bsearch_arguments s0 lo m:=
 getmem 32 LittleE 4 m (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP) /\
 getmem 32 LittleE 4 m (4+s0 R_ESP)=cdecl_arg s0 /\
 getmem 32 LittleE 4 m (8+s0 R_ESP)=search_element s0 lo /\
 getmem 32 LittleE 4 m (12+s0 R_ESP)=search_count s0 /\
 getmem 32 LittleE 4 m (16+s0 R_ESP)=search_width s0 /\
 getmem 32 LittleE 4 m (20+s0 R_ESP)=search_comparator s0.
Definition bsearch_world s0 lo m:=bsearch_saved s0 m /\bsearch_arguments s0 lo m /\
 (0<search_count s0 ->bsearch_data s0 m).
Definition bsearch_callback_protected s0 old new:=
 (forall d,d<=36 ->getmem 32 LittleE 4 new (msub 32 (s0 R_ESP) d)=getmem 32 LittleE 4 old (msub 32 (s0 R_ESP) d)) /\
 (forall off,off<=20 ->getmem 32 LittleE 4 new (off+s0 R_ESP)=getmem 32 LittleE 4 old (off+s0 R_ESP)).
Lemma bsearch_callback_protected_refl:forall s0 m,bsearch_callback_protected s0 m m.
Proof. intros;split;intros;reflexivity. Qed.
Lemma bsearch_initial_arguments:forall s0,bsearch_arguments s0 0 (bsearch_m4 s0).
Proof.
 intro;unfold bsearch_arguments.
 pose proof (bsearch_initial_above s0 0 ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA.
 rewrite !bsearch_initial_above by (clear;lia);repeat split;try reflexivity.
 unfold search_element,array_element,binary_arg2;rewrite N.mul_0_r,N.add_0_r,N.mod_small by apply getmem_bound;reflexivity.
Qed.
Lemma bsearch_initial_world:forall s0,bsearch_pre s0 ->bsearch_world s0 0 (bsearch_m4 s0).
Proof.
 intros s0 PRE;split;[apply bsearch_initial_saved;exact (proj1 PRE)|];split;[apply bsearch_initial_arguments|].
 intro POS;apply bsearch_frame_data;[exact PRE|exact POS|apply bsearch_initial_frame].
Qed.
Lemma bsearch_slot_read:forall s0 m d v p,4<=d ->d<=48 ->bsearch_avoids s0 p ->
 getmem 32 LittleE 1 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) v) p=getmem 32 LittleE 1 m p.
Proof.
 intros s0 m d v p LO HI NO;apply getmem_noverlap;apply noverlap_symmetry.
 eapply noverlap_shrink with (a1:=bsearch_window s0) (len1:=72);[|exact NO].
 unfold bsearch_window;rewrite stack_depth_difference,msub_sub by exact HI;rewrite N.mod_small by (clear - HI;lia);clear - LO HI;lia.
Qed.
Lemma bsearch_stack_store_data:forall s0 m d v,bsearch_pre s0 ->4<=d ->d<=48 ->0<search_count s0 ->bsearch_data s0 m ->
 bsearch_data s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) v).
Proof.
 intros s0 m d v PRE LO HI POS [KEY ARRAY];destruct ((proj2 PRE) POS) as [KSAFE ASAFE];split.
 - intros j J;rewrite bsearch_slot_read by (first[assumption|apply KSAFE;exact J]);apply KEY;exact J.
 - intros i j I J;rewrite bsearch_slot_read by (first[assumption|apply ASAFE;assumption]);apply ARRAY;assumption.
Qed.
Lemma bsearch_stack_store_world:forall s0 lo m d v,bsearch_pre s0 ->20<=d ->d<=48 ->bsearch_world s0 lo m ->
 bsearch_world s0 lo (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) v).
Proof.
 intros s0 lo m d v PRE LO HI [SAVED [ARGS DATA]];split.
 - unfold bsearch_saved in *;rewrite !deep_saved_word_frame by (clear - LO HI;lia);exact SAVED.
 - split.
   + unfold bsearch_arguments in *.
     pose proof (bsearch_stack_store_above m (s0 R_ESP) d 0 v ltac:(clear - LO;lia) HI ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA.
     rewrite !bsearch_stack_store_above by (clear - LO HI;lia);exact ARGS.
   + intro POS;apply bsearch_stack_store_data;[exact PRE|clear - LO;lia|exact HI|exact POS|apply DATA;exact POS].
Qed.
Lemma bsearch_callback_world:forall s0 lo old new,bsearch_world s0 lo old ->bsearch_callback_protected s0 old new ->
 bsearch_data s0 new ->bsearch_world s0 lo new.
Proof.
 intros s0 lo old new [SAVED [ARGS DATA]] [BELOW ABOVE] NEWDATA;split.
 - unfold bsearch_saved in *;rewrite !BELOW by (clear;lia);exact SAVED.
 - split.
   + unfold bsearch_arguments in *;pose proof (ABOVE 0 ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA.
     rewrite !ABOVE by (clear;lia);exact ARGS.
   + intros;exact NEWDATA.
Qed.
