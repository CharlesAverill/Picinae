(* Actual strlen arguments, suffix transport, exact return-memory frame. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_strings i386_binary_call i386_byte_copy i386_string_copy i386_bounded_copy i386_memory_copy i386_calls strlen_i386 strlen_proof.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_copy i386_truncating_memory i386_truncating_call i386_truncating_words strlcpy_i386 strlcpy_linked strlcpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strlcpy_final_written_fits:forall s0 k,k<=strlcpy_limit s0 ->k+(if negb (memory_copy_count s0=?0) then 1 else 0)<=memory_copy_count s0.
Proof.
 intros s0 k K;destruct (N.eq_dec (memory_copy_count s0) 0) as [ZERO|NZ].
 - unfold strlcpy_limit in K;rewrite ZERO in K |- *;cbn;clear - K;lia.
 - assert (POS:0<memory_copy_count s0) by (clear - NZ;lia).
   apply strlcpy_written_fits;assumption.
Qed.
Definition strlcpy_length_frame s0 h k sc:=strlcpy_stop s0 k /\strlcpy_history k h /\
 sc V_MEM32=truncating_copy_endmem s0 h k /\sc R_ESP=msub 32 (s0 R_ESP) 64 /\sc R_EDI=s0 R_EDI /\sc R_ESI=k /\
 sc R_EBX=0xb4f9c /\sc A_READ=s0 A_READ /\sc A_WRITE=s0 A_WRITE /\sc R_DF=s0 R_DF.
Lemma strlcpy_length_argument:forall s0 h k sc,truncating_copy_pre s0 ->strlcpy_length_frame s0 h k sc ->cdecl_arg sc=(binary_arg2 s0+k) mod 2^32.
Proof.
 intros s0 h k sc PRE ((K & PREFIX & STOP) & H & MEM & SP & DI & SI & BX & RD & WR & DF).
 unfold cdecl_arg;rewrite MEM,SP;psimpl;apply truncating_call_argument;[exact PRE|apply strlcpy_final_written_fits;exact K].
Qed.
Lemma strlcpy_length_original:forall s0 h k sc rest,truncating_copy_pre s0 ->strlcpy_length_frame s0 h k sc ->
 first_nul (sc V_MEM32) (cdecl_arg sc) rest ->first_nul (s0 V_MEM32) (binary_arg2 s0) (k+rest).
Proof.
 intros s0 h k sc rest PRE F FIRST;pose proof (strlcpy_length_argument s0 h k sc PRE F) as ARG.
 destruct F as ((K & PREFIX & STOP) & H & MEM & SP & DI & SI & BX & RD & WR & DF).
 rewrite MEM,ARG in FIRST;apply (truncating_call_first_nul s0 h k rest PRE (strlcpy_final_written_fits s0 k K) PREFIX FIRST).
Qed.
Lemma strlcpy_length_return:forall s0 h k sc rest x se,truncating_copy_pre s0 ->strlcpy_length_frame s0 h k sc ->
 first_nul (sc V_MEM32) (cdecl_arg sc) rest ->cdecl_returned sc rest x se ->se R_DF=s0 R_DF ->
 x=Addr 0x31592 /\strlcpy_after_length s0 se.
Proof.
 intros s0 h k sc rest x se PRE F FIRST RETURN DF.
 pose proof (strlcpy_length_original s0 h k sc rest PRE F FIRST) as ORIGINAL.
 destruct F as (STOP & H & MEM & SP & DI & SI & BX & RD & WR & CDF).
 pose proof (strlcpy_final_written_fits s0 k (proj1 STOP)) as FIT.
 unfold cdecl_returned in RETURN;rewrite MEM,SP in RETURN.
 rewrite (truncating_call_ra s0 h k PRE FIT) in RETURN.
 destruct RETURN as (PC & AX & ESP & MM & EBX & ESI & EDI & EBP & READ & WRITE).
 split;[exact PC|]. unfold strlcpy_after_length;exists h,k,rest.
 split;[exact STOP|]. split;[exact H|]. split;[exact ORIGINAL|].
 rewrite MM,ESP,ESI,EDI,AX,READ,WRITE,SI,DI,RD,WR;psimpl;repeat split;first[assumption|reflexivity].
Qed.
Lemma strlcpy_result_min:forall s0 k len,strlcpy_stop s0 k ->first_nul (s0 V_MEM32) (binary_arg2 s0) len ->k=N.min len (strlcpy_limit s0).
Proof. intros s0 k len (K & PREFIX & STOP) FIRST;exact (truncating_copy_stop_min (s0 V_MEM32) (binary_arg2 s0) k (strlcpy_limit s0) len PREFIX K STOP FIRST). Qed.
Lemma strlcpy_output_prefix:forall s0 h k,k<=strlcpy_limit s0 ->forall i,i<k ->
 getmem 32 LittleE 1 (truncating_copy_endmem s0 h k) (cdecl_arg s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+i).
Proof.
 intros s0 h k K i I;pose proof (strlcpy_limit_bound s0) as LB;assert (KB:k<2^32) by (clear - K LB;lia).
 unfold truncating_copy_endmem,copy_maybe_zero;destruct (negb (memory_copy_count s0=?0));[apply copy_terminated_prefix|apply copy_bytes_prefix];try exact KB;try exact I;clear - KB;lia.
Qed.
Lemma strlcpy_output_nul:forall s0 h k,0<memory_copy_count s0 ->getmem 32 LittleE 1 (truncating_copy_endmem s0 h k) (cdecl_arg s0+k)=0.
Proof.
 intros s0 h k POS;unfold truncating_copy_endmem,copy_maybe_zero;rewrite (proj2 (N.eqb_neq (memory_copy_count s0) 0) ltac:(clear - POS;lia));apply copy_terminated_zero.
Qed.
