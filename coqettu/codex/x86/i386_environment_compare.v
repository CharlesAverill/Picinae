(* A called strncmp observes the original name and environment entry. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_stringcmp i386_bounded_stringcmp.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame.
From Stdlib Require Import NArith Lia.
Open Scope N.
Lemma environment_value_original_read:forall s0 m j k,getenv_pre s0 ->environment_memory_frame s0 m ->environment_vector s0<>0 ->
 environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j ->
 environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->
 nonzero_prefix (s0 V_MEM32) (environment_entry (s0 V_MEM32) (environment_vector s0) j) k ->
 getmem 32 LittleE 1 m (environment_entry (s0 V_MEM32) (environment_vector s0) j+k)=
 getmem 32 LittleE 1 (s0 V_MEM32) (environment_entry (s0 V_MEM32) (environment_vector s0) j+k).
Proof.
 intros s0 m j k (_ & _ & _ & _ & _ & STRINGS) FRAME NV PREFIX NZ VALUES.
 apply environment_frame_read;[exact FRAME|apply STRINGS;assumption].
Qed.
Lemma environment_compare_transport:forall s0 m n j value,getenv_pre s0 ->environment_memory_frame s0 m ->
 environment_name (s0 V_MEM32) (cdecl_arg s0) n ->environment_vector s0<>0 ->
 environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j ->environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->
 bounded_byte_string_result m (cdecl_arg s0) (environment_entry (s0 V_MEM32) (environment_vector s0) j) n value ->
 bounded_byte_string_result (s0 V_MEM32) (cdecl_arg s0) (environment_entry (s0 V_MEM32) (environment_vector s0) j) n value.
Proof.
 intros s0 m n j value PRE FRAME NAME NV TABLE NZ [(ZERO & VALUE)|(k & K & PREFIX & STOP & VALUE)].
 - left;exact (conj ZERO VALUE).
 - pose proof (string_equal_prefix_right _ _ _ _ PREFIX) as CURRENTQ.
   pose proof (environment_value_prefix_back s0 m j k PRE FRAME NV TABLE NZ CURRENTQ) as ORIGINALQ.
   destruct NAME as (NPOS & (NB & NAMENZ & NAMEZERO) & NAMESIGN).
   assert (READP:forall i,i<=k ->getmem 32 LittleE 1 m (cdecl_arg s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+i)).
   { intros i I;apply environment_frame_read;[exact FRAME|apply environment_name_byte_avoids;[exact PRE|]].
     intros z Z;apply NAMENZ;clear - Z I K;lia. }
   assert (READQ:forall i,i<=k ->
    getmem 32 LittleE 1 m (environment_entry (s0 V_MEM32) (environment_vector s0) j+i)=
    getmem 32 LittleE 1 (s0 V_MEM32) (environment_entry (s0 V_MEM32) (environment_vector s0) j+i)).
   { intros i I;apply environment_value_original_read;try assumption.
     intros z Z;apply ORIGINALQ;clear - Z I;lia. }
   right;exists k;split;[exact K|]. split.
   + split.
     * intros i I;rewrite <-(READP i ltac:(clear - I;lia)),<-(READQ i ltac:(clear - I;lia));apply (proj1 PREFIX);exact I.
     * intros i I;apply NAMENZ;clear - I K;lia.
   + rewrite READP,READQ in STOP,VALUE by (clear;lia);exact (conj STOP VALUE).
Qed.
Lemma environment_compare_zero_original:forall s0 m n j value,getenv_pre s0 ->environment_memory_frame s0 m ->
 environment_name (s0 V_MEM32) (cdecl_arg s0) n ->environment_vector s0<>0 ->
 environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j ->environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->
 bounded_byte_string_result m (cdecl_arg s0) (environment_entry (s0 V_MEM32) (environment_vector s0) j) n value ->
 (value=0 <->forall i,i<n ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+i)=
 getmem 32 LittleE 1 (s0 V_MEM32) (environment_entry (s0 V_MEM32) (environment_vector s0) j+i)).
Proof.
 intros s0 m n j value PRE FRAME NAME NV TABLE NZ RESULT.
 apply environment_compare_zero.
 - exact (proj1 (proj2 (proj1 (proj2 NAME)))).
 - exact (environment_compare_transport s0 m n j value PRE FRAME NAME NV TABLE NZ RESULT).
Qed.
