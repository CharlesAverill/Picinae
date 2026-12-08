(* Count-cell writes and child-stack writes preserve the caller's saved words. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_deep_stack i386_memory i386_span_outer.
From Picinae.coqettu.codex.x86 Require Import lsearch_memory lsearch_world lsearch_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_preserved_window_word:forall s0 m value p,lsearch_pre s0 ->msub 32 p (lsearch_window s0)+4<=96 ->
 getmem 32 LittleE 4 (setmem 32 LittleE 4 m (linear_count_pointer s0) value) p=getmem 32 LittleE 4 m p.
Proof.
 intros s0 m value p PRE IN;apply getmem_noverlap.
 eapply noverlap_shrink with (a1:=lsearch_window s0) (len1:=96);[exact IN|exact (proj1(proj2 PRE))].
Qed.
Lemma lsearch_increment_below:forall s0 m d,lsearch_pre s0 ->d<=32 ->
 getmem 32 LittleE 4 (linear_increment_memory s0 m) (msub 32 (s0 R_ESP) d)=getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d).
Proof.
 intros s0 m d PRE D;unfold linear_increment_memory;apply lsearch_preserved_window_word;[exact PRE|].
 unfold lsearch_window;rewrite stack_depth_difference,msub_sub by (clear - D;lia);rewrite N.mod_small by (clear - D;lia);clear - D;lia.
Qed.
Lemma lsearch_increment_above:forall s0 m off,lsearch_pre s0 ->off<=20 ->
 getmem 32 LittleE 4 (linear_increment_memory s0 m) (off+s0 R_ESP)=getmem 32 LittleE 4 m (off+s0 R_ESP).
Proof.
 intros s0 m off PRE OFF;unfold linear_increment_memory;apply lsearch_preserved_window_word;[exact PRE|].
 unfold lsearch_window;rewrite msub_msub_distr,(N.add_comm off (s0 R_ESP)),add_msub_l.
 rewrite !N.mod_small by (clear - OFF;lia);clear - OFF;lia.
Qed.
Lemma lsearch_increment_final:forall s0 seed,lsearch_pre s0 ->lsearch_world s0 seed ->lsearch_final_memory s0 (linear_increment_memory s0 seed).
Proof.
 intros s0 seed PRE (SAVED & ARGS & COUNT & DATA);split.
 - unfold lsearch_saved in *;rewrite !lsearch_increment_below by (first[exact PRE|clear;lia]);exact SAVED.
 - unfold lsearch_arguments in *;pose proof (lsearch_increment_above s0 seed 0 PRE ltac:(clear;lia)) as RA.
   rewrite N.add_0_l in RA;rewrite RA;rewrite !lsearch_increment_above by (first[exact PRE|clear;lia]);exact ARGS.
Qed.
Lemma lsearch_deep_saved_read:forall m sp d r value,48<=d ->d<=72 ->r<=32 ->
 getmem 32 LittleE 4 (setmem 32 LittleE 4 m (msub 32 sp d) value) (msub 32 sp r)=getmem 32 LittleE 4 m (msub 32 sp r).
Proof.
 intros m sp d r value LO HI R;apply getmem_frame;left;rewrite stack_depth_difference.
 - unfold msub;rewrite (N.mod_small d (2^32)) by (clear - HI;lia);rewrite N.mod_small by (clear - LO HI R;lia);clear - LO HI R;lia.
 - rewrite msub_sub by (clear - LO R;lia);rewrite N.mod_small by (clear - HI;lia);clear - LO R;lia.
Qed.
Lemma lsearch_stack_final:forall s0 m d value,48<=d ->d<=72 ->lsearch_final_memory s0 m ->
 lsearch_final_memory s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) value).
Proof.
 intros s0 m d value LO HI [SAVED ARGS];split.
 - unfold lsearch_saved in *;rewrite !lsearch_deep_saved_read by (clear - LO HI;lia);exact SAVED.
 - unfold lsearch_arguments in *;pose proof(lsearch_stack_above m (s0 R_ESP) d 0 value ltac:(clear - LO;lia) HI ltac:(clear;lia)) as RA.
   rewrite N.add_0_l in RA;rewrite RA;rewrite !lsearch_stack_above by (clear - LO HI;lia);exact ARGS.
Qed.
Lemma lsearch_copy_memory_final:forall s0 seed,lsearch_pre s0 ->lsearch_world s0 seed ->lsearch_final_memory s0 (lsearch_copy_memory s0 seed).
Proof.
 intros s0 seed PRE WORLD;unfold lsearch_copy_memory,lsearch_copy_arg3,lsearch_copy_arg2,lsearch_copy_arg1.
 do 4(apply lsearch_stack_final;[clear;lia|clear;lia|]);apply lsearch_increment_final;assumption.
Qed.
