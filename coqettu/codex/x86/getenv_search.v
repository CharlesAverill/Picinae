(* Transport the first strchrnul result and its actual stack writes. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_strings i386_byte_search i386_binary_call strchrnul_support.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack getenv_initial.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma getenv_search_result_transport:forall s0 sc value,getenv_pre s0 ->getenv_search_frame s0 sc ->strchrnul_result sc value ->
 exists n,environment_name_stop (s0 V_MEM32) (cdecl_arg s0) n /\value=(cdecl_arg s0+n) mod 2^32.
Proof.
 intros s0 sc value PRE F (n & (PREFIX & MATCH) & STOP & VALUE).
 pose proof (getenv_search_args s0 sc F) as [ARG CHAR].
 destruct F as [(MEM & SP & RD & WR) _].
 rewrite ARG,MEM in PREFIX,MATCH;rewrite ARG,CHAR,MEM in STOP;rewrite ARG in VALUE.
 assert (CURRENT:environment_name_stop (getenv_search_entry s0) (cdecl_arg s0) n).
 { unfold environment_name_stop;split;[exact PREFIX|]. split;[|exact STOP].
   unfold nonmatching_prefix in *;rewrite CHAR in MATCH;exact MATCH. }
 exists n;split;[|exact VALUE].
 eapply environment_name_stop_transport;[exact PRE|apply getenv_search_memory_frame|exact CURRENT].
Qed.
Lemma getenv_search_exit_memory:forall s0 sc,getenv_search_frame s0 sc ->
 environment_memory_frame s0 (strchrnul_memory sc).
Proof.
 intros s0 sc F;pose proof (getenv_search_args s0 sc F) as [ARG CHAR].
 destruct F as [(MEM & SP & RD & WR) _].
 unfold strchrnul_memory;rewrite CHAR.
 unfold strchrnul_snapshot,strchrnul_m2,strchrnul_m1,save4_registers;cbn beta iota zeta.
 rewrite MEM,SP;psimpl.
 do 5 (apply environment_stack_store_frame;[lia|lia|]);apply getenv_search_memory_frame.
Qed.
Lemma getenv_search_exit_saved:forall s0 sc,getenv_pre s0 ->getenv_search_frame s0 sc ->
 environment_saved4 s0 (strchrnul_memory sc).
Proof.
 intros s0 sc PRE F;pose proof (getenv_search_args s0 sc F) as [ARG CHAR].
 destruct F as [(MEM & SP & RD & WR) _].
 unfold strchrnul_memory;rewrite CHAR.
 unfold strchrnul_snapshot,strchrnul_m2,strchrnul_m1,save4_registers;cbn beta iota zeta.
 rewrite MEM,SP;psimpl.
 do 5 (apply environment_store_saved4;[lia|lia|]);apply getenv_search_saved4;exact (proj1 PRE).
Qed.
Lemma getenv_search_exit_ra:forall s0 sc,getenv_search_frame s0 sc ->
 getmem 32 LittleE 4 (strchrnul_memory sc) (sc R_ESP)=0x501f5.
Proof.
 intros s0 sc F;pose proof (getenv_search_args s0 sc F) as [ARG CHAR].
 destruct F as [(MEM & SP & RD & WR) _].
 unfold strchrnul_memory;rewrite CHAR.
 unfold strchrnul_snapshot,strchrnul_m2,strchrnul_m1,save4_registers;cbn beta iota zeta.
 rewrite MEM,SP;psimpl.
 unfold getenv_search_entry;rewrite getmem_setmem by lia;reflexivity.
Qed.
