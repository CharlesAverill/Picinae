(* Actual three copied arguments before each CALLstrncmp. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_strings strncmp_support.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack getenv_initial.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition getenv_compare_m1 s0 m n:=setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 36) n.
Definition getenv_compare_m2 s0 m n q:=setmem 32 LittleE 4 (getenv_compare_m1 s0 m n) (msub 32 (s0 R_ESP) 40) q.
Definition getenv_compare_m3 s0 m n q:=setmem 32 LittleE 4 (getenv_compare_m2 s0 m n q) (msub 32 (s0 R_ESP) 44) (cdecl_arg s0).
Definition getenv_compare_entry s0 m n q:=setmem 32 LittleE 4 (getenv_compare_m3 s0 m n q) (msub 32 (s0 R_ESP) 48) 0x5022d.
Lemma getenv_compare_memory_frame:forall s0 m n q,environment_memory_frame s0 m ->environment_memory_frame s0 (getenv_compare_entry s0 m n q).
Proof.
 intros s0 m n q FRAME;unfold getenv_compare_entry,getenv_compare_m3,getenv_compare_m2,getenv_compare_m1.
 do 4 (apply environment_stack_store_frame;[lia|lia|]);exact FRAME.
Qed.
Lemma getenv_compare_saved4:forall s0 m n q,environment_saved4 s0 m ->environment_saved4 s0 (getenv_compare_entry s0 m n q).
Proof.
 intros s0 m n q FRAME;unfold getenv_compare_entry,getenv_compare_m3,getenv_compare_m2,getenv_compare_m1.
 do 4 (apply environment_store_saved4;[lia|lia|]);exact FRAME.
Qed.
Lemma getenv_compare_args:forall s0 m n q sc,n<2^32 ->q<2^32 ->
 getenv_exact_frame s0 (getenv_compare_entry s0 m n q) 48 sc ->
 cdecl_arg sc=cdecl_arg s0 /\strncmp_arg2 sc=q /\strncmp_count sc=n.
Proof.
 intros s0 m n q sc N Q (MEM & SP & RD & WR).
 unfold cdecl_arg at 1;unfold strncmp_arg2,strncmp_count;rewrite MEM,SP;psimpl.
 unfold getenv_compare_entry,getenv_compare_m3,getenv_compare_m2,getenv_compare_m1.
 repeat split;rewrite !deep_saved_word_frame by lia;rewrite getmem_setmem by lia;
 apply N.mod_small;first[assumption|apply getmem_bound].
Qed.
Lemma getenv_compare_pre:forall s0 m n j sc,getenv_pre s0 ->environment_memory_frame s0 m ->
 environment_name (s0 V_MEM32) (cdecl_arg s0) n ->environment_vector s0<>0 ->
 environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j ->environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->
 models x86typctx sc ->
 getenv_exact_frame s0 (getenv_compare_entry s0 m n (environment_entry (s0 V_MEM32) (environment_vector s0) j)) 48 sc ->strncmp_pre sc.
Proof.
 intros s0 m n j sc PRE FRAME NAME NV TABLE QNZ MDL F.
 assert (N:n<2^32) by exact (proj1 (proj1 (proj2 NAME))).
 assert (Q:environment_entry (s0 V_MEM32) (environment_vector s0) j<2^32) by (unfold environment_entry;apply getmem_bound).
 pose proof (getenv_compare_args s0 m n _ sc N Q F) as (ARG & ARG2 & COUNT).
 pose proof (getenv_compare_memory_frame s0 m n (environment_entry (s0 V_MEM32) (environment_vector s0) j) FRAME) as MF.
 destruct F as (MEM & SP & RD & WR).
 split;[exact MDL|]. split.
 - intros k K PREFIX;rewrite COUNT in K;rewrite ARG,MEM in PREFIX;rewrite ARG.
   pose proof (environment_name_prefix_back s0 _ k PRE MF PREFIX) as ORIGINAL.
   pose proof (environment_name_byte_avoids s0 k PRE ORIGINAL) as NO.
   unfold strncmp_window;rewrite SP;psimpl.
   apply (descending_stack_subregion (s0 R_ESP) 96 68 36 (cdecl_arg s0+k) 1);[clear;lia|clear;lia|exact NO].
 - intros k K PREFIX;rewrite COUNT in K;rewrite ARG2,MEM in PREFIX;rewrite ARG2.
   pose proof (environment_value_prefix_back s0 _ j k PRE MF NV TABLE QNZ PREFIX) as ORIGINAL.
   destruct PRE as (_ & _ & _ & _ & _ & STRINGS);pose proof (STRINGS j NV TABLE QNZ k ORIGINAL) as NO.
   unfold strncmp_window;rewrite SP;psimpl.
   apply (descending_stack_subregion (s0 R_ESP) 96 68 36 (environment_entry (s0 V_MEM32) (environment_vector s0) j+k) 1);[clear;lia|clear;lia|exact NO].
Qed.
