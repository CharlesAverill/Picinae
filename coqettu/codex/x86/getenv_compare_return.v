(* The called comparison preserves original environment data and caller slots. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_strings i386_bounded_stringcmp strncmp_support.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack i386_environment_compare getenv_initial getenv_compare_setup.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma getenv_compare_exit_memory:forall s0 m n q sc stop,environment_memory_frame s0 m ->
 getenv_exact_frame s0 (getenv_compare_entry s0 m n q) 48 sc ->environment_memory_frame s0 (strncmp_memory sc stop).
Proof.
 intros s0 m n q sc [k|] MF (MEM & SP & RD & WR);
 unfold strncmp_memory,save4_memory,save4_registers;rewrite MEM,SP;psimpl.
 - do 6 (apply environment_stack_store_frame;[clear;lia|clear;lia|]);apply getenv_compare_memory_frame;exact MF.
 - do 4 (apply environment_stack_store_frame;[clear;lia|clear;lia|]);apply getenv_compare_memory_frame;exact MF.
Qed.
Lemma getenv_compare_exit_saved:forall s0 m n q sc stop,environment_saved4 s0 m ->
 getenv_exact_frame s0 (getenv_compare_entry s0 m n q) 48 sc ->environment_saved4 s0 (strncmp_memory sc stop).
Proof.
 intros s0 m n q sc [k|] SAVED (MEM & SP & RD & WR);
 unfold strncmp_memory,save4_memory,save4_registers;rewrite MEM,SP;psimpl.
 - do 6 (apply environment_store_saved4;[clear;lia|clear;lia|]);apply getenv_compare_saved4;exact SAVED.
 - do 4 (apply environment_store_saved4;[clear;lia|clear;lia|]);apply getenv_compare_saved4;exact SAVED.
Qed.
Lemma getenv_compare_exit_ra:forall s0 m n q sc stop,
 getenv_exact_frame s0 (getenv_compare_entry s0 m n q) 48 sc ->
 getmem 32 LittleE 4 (strncmp_memory sc stop) (sc R_ESP)=0x5022d.
Proof.
 intros s0 m n q sc stop (MEM & SP & RD & WR).
 pose proof (strncmp_outer_word sc stop 0 ltac:(clear;lia) ltac:(left;clear;lia)) as RA.
 rewrite N.add_0_l in RA;rewrite RA,MEM,SP.
 unfold getenv_compare_entry;rewrite getmem_setmem by (clear;lia);reflexivity.
Qed.
Lemma getenv_compare_result_original:forall s0 m n j sc value,getenv_pre s0 ->environment_memory_frame s0 m ->
 environment_name (s0 V_MEM32) (cdecl_arg s0) n ->environment_vector s0<>0 ->
 environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j ->environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->
 getenv_exact_frame s0 (getenv_compare_entry s0 m n (environment_entry (s0 V_MEM32) (environment_vector s0) j)) 48 sc ->
 bounded_byte_string_result (sc V_MEM32) (cdecl_arg sc) (strncmp_arg2 sc) (strncmp_count sc) value ->
 bounded_byte_string_result (s0 V_MEM32) (cdecl_arg s0) (environment_entry (s0 V_MEM32) (environment_vector s0) j) n value.
Proof.
 intros s0 m n j sc value PRE MF NAME NV TABLE NZ F RESULT.
 assert (N:n<2^32) by exact (proj1 (proj1 (proj2 NAME))).
 assert (Q:environment_entry (s0 V_MEM32) (environment_vector s0) j<2^32) by (unfold environment_entry;apply getmem_bound).
 pose proof (getenv_compare_args s0 m n _ sc N Q F) as (ARG & ARG2 & COUNT).
 rewrite ARG,ARG2,COUNT,(proj1 F) in RESULT.
 exact (environment_compare_transport s0 _ n j value PRE (getenv_compare_memory_frame s0 m n _ MF) NAME NV TABLE NZ RESULT).
Qed.
