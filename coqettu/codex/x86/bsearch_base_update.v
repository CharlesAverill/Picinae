(* Preserve caller frame/data while updating the original base argument slot. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_deep_stack i386_span_outer.
From Picinae.coqettu.codex.x86 Require Import i386_array_search bsearch_memory bsearch_world.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma bsearch_base_read_above:forall m sp value k,k<6 ->k<>2 ->
 getmem 32 LittleE 4 (setmem 32 LittleE 4 m (8+sp) value) (4*k+sp)=getmem 32 LittleE 4 m (4*k+sp).
Proof.
 intros m sp value k K NE;apply getmem_noverlap.
 replace (4*k+sp) with (sp+4*k) by (clear;lia).
 replace (8+sp) with (sp+4*2) by (clear;lia).
 apply distinct_wide_cells with (n:=6);clear - K NE;lia.
Qed.
Lemma bsearch_base_read_below:forall m sp value d,4<=d ->d<=16 ->
 getmem 32 LittleE 4 (setmem 32 LittleE 4 m (8+sp) value) (msub 32 sp d)=getmem 32 LittleE 4 m (msub 32 sp d).
Proof.
 intros m sp value d LO HI;apply getmem_noverlap.
 eapply noverlap_shrink with (a1:=msub 32 sp d) (len1:=d);[rewrite msub_diag;clear - LO;lia|].
 apply span_outer_above_avoids;clear - LO HI;lia.
Qed.
Lemma bsearch_base_read_data:forall s0 m value p,bsearch_avoids s0 p ->
 getmem 32 LittleE 1 (setmem 32 LittleE 4 m (8+s0 R_ESP) value) p=getmem 32 LittleE 1 m p.
Proof.
 intros s0 m value p NO;apply getmem_noverlap;apply noverlap_symmetry.
 eapply noverlap_shrink with (a1:=bsearch_window s0) (len1:=72);[|exact NO].
 unfold bsearch_window;rewrite msub_msub_distr.
 rewrite (N.add_comm 8 (s0 R_ESP)),add_msub_l;change (60<=72);lia.
Qed.
Lemma bsearch_update_base_world:forall s0 lo newlo m,bsearch_pre s0 ->bsearch_world s0 lo m ->
 bsearch_world s0 newlo (setmem 32 LittleE 4 m (8+s0 R_ESP) (search_element s0 newlo)).
Proof.
 intros s0 lo newlo m PRE [SAVED [ARGS DATA]];split.
 - unfold bsearch_saved in *;rewrite !bsearch_base_read_below by (clear;lia);exact SAVED.
 - split.
   + unfold bsearch_arguments in *.
     pose proof (bsearch_base_read_above m (s0 R_ESP) (search_element s0 newlo) 0 ltac:(clear;lia) ltac:(clear;lia)) as RA.
     change (getmem 32 LittleE 4 (setmem 32 LittleE 4 m (8+s0 R_ESP) (search_element s0 newlo)) (s0 R_ESP)=getmem 32 LittleE 4 m (s0 R_ESP)) in RA;rewrite RA.
     replace (4+s0 R_ESP) with (4*1+s0 R_ESP) by reflexivity.
     replace (12+s0 R_ESP) with (4*3+s0 R_ESP) by reflexivity.
     replace (16+s0 R_ESP) with (4*4+s0 R_ESP) by reflexivity.
     replace (20+s0 R_ESP) with (4*5+s0 R_ESP) by reflexivity.
     rewrite !bsearch_base_read_above by (clear;lia).
     rewrite getmem_setmem by (clear;lia);rewrite N.mod_small by (unfold search_element;apply array_element_bound).
     destruct ARGS as (RA0 & KEY & BASE & NC & WIDTH & CMP);repeat split;assumption || reflexivity.
   + intro POS;destruct ((proj2 PRE) POS) as [KS AS];destruct (DATA POS) as [KD AD];split.
     * intros j J;rewrite bsearch_base_read_data by (apply KS;exact J);apply KD;exact J.
     * intros i j I J;rewrite bsearch_base_read_data by (apply AS;assumption);apply AD;assumption.
Qed.
