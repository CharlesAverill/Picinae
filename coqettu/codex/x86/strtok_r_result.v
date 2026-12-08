(* Exact conditional token-byte and save-pointer writes. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_strings i386_binary_call i386_span_outer i386_accept_span.

From Picinae.coqettu.codex.x86 Require Import i386_token_span.
From Picinae.coqettu.codex.x86 Require Import strtok_r_memory strtok_r_second_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strtok_r_end s0 skip count:=strtok_r_token s0 skip+count.
Definition strtok_r_next s0 skip count:=
 if getmem 32 LittleE 1 (s0 V_MEM32) (strtok_r_end s0 skip count)=?0 then 0 else (strtok_r_end s0 skip count+1) mod 2^32.
Definition strtok_r_cut_memory s0 skip count m:=
 if getmem 32 LittleE 1 (s0 V_MEM32) (strtok_r_end s0 skip count)=?0 then m else setmem 32 LittleE 1 m (strtok_r_end s0 skip count) 0.
Definition strtok_r_clear s0 m:=setmem 32 LittleE 4 m (strtok_r_state s0) 0.
Definition strtok_r_updates s0 skip count m:=setmem 32 LittleE 4 (strtok_r_cut_memory s0 skip count m) (strtok_r_state s0) (strtok_r_next s0 skip count).
Definition strtok_r_result s0 ret m:=
 (strtok_r_input s0=0 /\ret=0 /\m=strtok_r_m3 s0) \/
 (strtok_r_input s0<>0 /\exists seed skip,span_outer_memory_frame s0 seed /\strtok_r_saved s0 seed /\
  accept_span_stop (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip /\
  getmem 32 LittleE 1 (s0 V_MEM32) (strtok_r_input s0+skip)=0 /\ret=0 /\m=strtok_r_clear s0 seed) \/
 (strtok_r_input s0<>0 /\exists seed skip count,span_outer_memory_frame s0 seed /\strtok_r_saved s0 seed /\
  token_span (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip count /\
  ret=strtok_r_token s0 skip /\m=strtok_r_updates s0 skip count seed).
Lemma strtok_r_end_protected:forall s0 skip count,strtok_r_pre s0 ->strtok_r_input s0<>0 ->
 token_span (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip count ->strtok_r_protected s0 (strtok_r_end s0 skip count) 1.
Proof.
 intros s0 skip count PRE NZ TOKEN.
 pose proof (proj1 (proj2 ((proj2 (proj2 PRE)) NZ)) (skip+count) (token_span_prefix_nonzero _ _ _ _ _ TOKEN)) as SAFE.
 assert (SMALL:strtok_r_protected s0 (strtok_r_input s0+(skip+count)) 1).
 { apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;exact SAFE];rewrite msub_diag;clear;lia. }
 unfold strtok_r_protected,strtok_r_end,strtok_r_token,token_start in *.
 rewrite <-overlap_mod_r,mp2_add_l,<-N.add_assoc,overlap_mod_r;exact SMALL.
Qed.
Lemma strtok_r_clear_slot:forall s0 m d,strtok_r_pre s0 ->d<=144 ->
 getmem 32 LittleE 4 (strtok_r_clear s0 m) (msub 32 (s0 R_ESP) d)=getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d).
Proof. intros;unfold strtok_r_clear;apply getmem_noverlap;apply strtok_r_protected_slot;[exact (proj1 (proj2 H))|exact H0]. Qed.
Lemma strtok_r_clear_above:forall s0 m off,strtok_r_pre s0 ->off<=12 ->
 getmem 32 LittleE 4 (strtok_r_clear s0 m) (off+s0 R_ESP)=getmem 32 LittleE 4 m (off+s0 R_ESP).
Proof. intros;unfold strtok_r_clear;apply getmem_noverlap;apply strtok_r_protected_above;[exact (proj1 (proj2 H))|exact H0]. Qed.
Lemma strtok_r_updates_slot:forall s0 skip count m d,strtok_r_pre s0 ->strtok_r_input s0<>0 ->
 token_span (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip count ->d<=144 ->
 getmem 32 LittleE 4 (strtok_r_updates s0 skip count m) (msub 32 (s0 R_ESP) d)=getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d).
Proof.
 intros s0 skip count m d PRE NZ TOKEN D;unfold strtok_r_updates;rewrite getmem_noverlap by (apply strtok_r_protected_slot;[exact (proj1 (proj2 PRE))|exact D]).
 unfold strtok_r_cut_memory;destruct (_=?0);[reflexivity|];apply getmem_noverlap;apply strtok_r_protected_slot;[apply strtok_r_end_protected;assumption|exact D].
Qed.
Lemma strtok_r_updates_above:forall s0 skip count m off,strtok_r_pre s0 ->strtok_r_input s0<>0 ->
 token_span (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip count ->off<=12 ->
 getmem 32 LittleE 4 (strtok_r_updates s0 skip count m) (off+s0 R_ESP)=getmem 32 LittleE 4 m (off+s0 R_ESP).
Proof.
 intros s0 skip count m off PRE NZ TOKEN OFF;unfold strtok_r_updates;rewrite getmem_noverlap by (apply strtok_r_protected_above;[exact (proj1 (proj2 PRE))|exact OFF]).
 unfold strtok_r_cut_memory;destruct (_=?0);[reflexivity|];apply getmem_noverlap;apply strtok_r_protected_above;[apply strtok_r_end_protected;assumption|exact OFF].
Qed.
Lemma strtok_r_clear_saved:forall s0 m,strtok_r_pre s0 ->strtok_r_saved s0 m ->strtok_r_saved s0 (strtok_r_clear s0 m).
Proof. intros;unfold strtok_r_saved in *;rewrite !strtok_r_clear_slot by (try assumption;clear;lia);exact H0. Qed.
Lemma strtok_r_updates_saved:forall s0 skip count m,strtok_r_pre s0 ->strtok_r_input s0<>0 ->
 token_span (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip count ->strtok_r_saved s0 m ->strtok_r_saved s0 (strtok_r_updates s0 skip count m).
Proof. intros;unfold strtok_r_saved in *;rewrite !strtok_r_updates_slot by (try assumption;clear;lia);exact H2. Qed.
Lemma strtok_r_result_original_ra:forall s0 ret m,strtok_r_pre s0 ->strtok_r_result s0 ret m ->
 getmem 32 LittleE 4 m (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
 intros s0 ret m PRE [[ZERO [RET ->]]|[[NZ (seed & skip & MF & SAVED & SKIP & ZERO & RET & ->)]|[NZ (seed & skip & count & MF & SAVED & TOKEN & RET & ->)]]].
 - pose proof (span_outer_above_read s0 (strtok_r_m3 s0) 0 (strtok_r_m3_frame s0) ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;exact RA.
 - pose proof (strtok_r_clear_above s0 seed 0 PRE ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA.
   pose proof (span_outer_above_read s0 seed 0 MF ltac:(clear;lia)) as BASE;rewrite N.add_0_l in BASE;exact BASE.
 - pose proof (strtok_r_updates_above s0 skip count seed 0 PRE NZ TOKEN ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA.
   pose proof (span_outer_above_read s0 seed 0 MF ltac:(clear;lia)) as BASE;rewrite N.add_0_l in BASE;exact BASE.
Qed.
