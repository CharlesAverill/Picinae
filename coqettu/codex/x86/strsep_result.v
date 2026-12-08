(* Exact token/pointer stores over the original execution-derived span stop. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_string_span i386_memory i386_span_outer i386_span_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_span_transport strsep_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strsep_next s0 k:=if getmem 32 LittleE 1 (s0 V_MEM32) (strsep_input s0+k)=?0 then 0 else (strsep_input s0+k+1) mod 2^32.
Definition strsep_cut_memory s0 k m:=if getmem 32 LittleE 1 (s0 V_MEM32) (strsep_input s0+k)=?0 then m else setmem 32 LittleE 1 m (strsep_input s0+k) 0.
Definition strsep_updates s0 k m:=setmem 32 LittleE 4 (strsep_cut_memory s0 k m) (cdecl_arg s0) (strsep_next s0 k).
Definition strsep_result s0 m:=
 (strsep_input s0=0 /\m=strsep_m3 s0) \/
 (strsep_input s0<>0 /\exists seed k,span_outer_memory_frame s0 seed /\strsep_saved s0 seed /\
 string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k /\m=strsep_updates s0 k seed).
Lemma strsep_stop_protected:forall s0 k,strsep_pre s0 ->strsep_input s0<>0 ->
 string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k ->strsep_protected s0 (strsep_input s0+k) 1.
Proof.
 intros s0 k PRE NZ STOP;pose proof (proj1 (proj2 ((proj2 (proj2 PRE)) NZ)) k (string_span_prefix_nonzero _ _ _ _ (proj1 STOP))) as SAFE.
 apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;exact SAFE];rewrite msub_diag;clear;lia.
Qed.
Lemma strsep_cut_stack_slot:forall s0 k m d,strsep_pre s0 ->strsep_input s0<>0 ->
 string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k ->d<=144 ->
 getmem 32 LittleE 4 (strsep_cut_memory s0 k m) (msub 32 (s0 R_ESP) d)=getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d).
Proof.
 intros s0 k m d PRE NZ STOP D;unfold strsep_cut_memory;destruct (_=?0);[reflexivity|];apply getmem_noverlap;apply strsep_protected_slot;[apply strsep_stop_protected;assumption|exact D].
Qed.
Lemma strsep_updates_stack_slot:forall s0 k m d,strsep_pre s0 ->strsep_input s0<>0 ->
 string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k ->d<=144 ->
 getmem 32 LittleE 4 (strsep_updates s0 k m) (msub 32 (s0 R_ESP) d)=getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d).
Proof.
 intros s0 k m d PRE NZ STOP D;unfold strsep_updates;rewrite getmem_noverlap by (apply strsep_protected_slot;[exact (proj1 (proj2 PRE))|exact D]);apply strsep_cut_stack_slot;assumption.
Qed.
Lemma strsep_updates_above:forall s0 k m off,strsep_pre s0 ->strsep_input s0<>0 ->
 string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k ->off<=12 ->
 getmem 32 LittleE 4 (strsep_updates s0 k m) (off+s0 R_ESP)=getmem 32 LittleE 4 m (off+s0 R_ESP).
Proof.
 intros s0 k m off PRE NZ STOP OFF;unfold strsep_updates;rewrite getmem_noverlap by (apply strsep_protected_above;[exact (proj1 (proj2 PRE))|exact OFF]).
 unfold strsep_cut_memory;destruct (_=?0);[reflexivity|];apply getmem_noverlap;apply strsep_protected_above;[apply strsep_stop_protected;assumption|exact OFF].
Qed.
Lemma strsep_updates_saved:forall s0 k m,strsep_pre s0 ->strsep_input s0<>0 ->
 string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k ->strsep_saved s0 m ->strsep_saved s0 (strsep_updates s0 k m).
Proof. intros;unfold strsep_saved in *;rewrite !strsep_updates_stack_slot by (try assumption;clear;lia);exact H2. Qed.
Lemma strsep_result_original_ra:forall s0 m,strsep_pre s0 ->strsep_result s0 m ->getmem 32 LittleE 4 m (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
 intros s0 m PRE [[ZERO ->]|[NZ (seed & k & FRAME & SAVED & STOP & ->)]].
 - pose proof (span_outer_above_read s0 (strsep_m3 s0) 0 (strsep_m3_frame s0) ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;exact RA.
 - pose proof (strsep_updates_above s0 k seed 0 PRE NZ STOP ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA.
   pose proof (span_outer_above_read s0 seed 0 FRAME ltac:(clear;lia)) as BASE;rewrite N.add_0_l in BASE;exact BASE.
Qed.
Lemma strsep_pointer_updated:forall s0 m,strsep_result s0 m ->strsep_input s0<>0 ->exists seed k,
 string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k /\m=strsep_updates s0 k seed /\getmem 32 LittleE 4 m (cdecl_arg s0)=strsep_next s0 k.
Proof.
 intros s0 m [[ZERO EQ]|[NZ (seed & k & FRAME & SAVED & STOP & EQ)]] NON;[contradiction|].
 exists seed,k;split;[exact STOP|];split;[exact EQ|];rewrite EQ;unfold strsep_updates;rewrite getmem_setmem by (clear;lia);unfold strsep_next;destruct (_=?0);[reflexivity|rewrite N.mod_mod by (clear;lia);reflexivity].
Qed.
