(* Four saved registers, original input and a64-bit negative accumulator. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_strings i386_bits.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal32 i386_decimal_pair.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition decimal64_pre s0:=models x86typctx s0 /\forall j,nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) j ->
 ~overlap 32 (msub 32 (s0 R_ESP) 16) 16 (cdecl_arg s0+j) 1.
Definition decimal64_frame s0 s:=s V_MEM32=save4_registers s0 /\s R_ESP=msub 32 (s0 R_ESP) 16 /\
 s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE.
Definition decimal64_spaces s0 s:=decimal64_frame s0 s /\exists w,
 decimal_spaces (s0 V_MEM32) (cdecl_arg s0) w /\nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) w /\s R_EDX=(cdecl_arg s0+w) mod 2^32.
Definition decimal64_sign s0 s:=decimal64_frame s0 s /\exists w,
 decimal_spaces (s0 V_MEM32) (cdecl_arg s0) w /\nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) w /\
 ~decimal_space (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)) /\s R_EDX=(cdecl_arg s0+w) mod 2^32 /\
 s R_ECX=scast 8 32 (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)).
Definition decimal64_start s0 s:=decimal64_frame s0 s /\exists w step neg,
 decimal32_header s0 w step neg /\nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) (w+step) /\
 s R_EDX=(cdecl_arg s0+(w+step)) mod 2^32 /\s R_EBP=(if neg then 1 else 0).
Definition decimal64_accum lo hi v:=lo<2^32 /\hi<2^32 /\decimal_pair lo hi=msub 64 0 v.
Definition decimal64_loop s0 w step neg k s:=decimal64_frame s0 s /\decimal32_header s0 w step neg /\
 decimal_digits (s0 V_MEM32) (cdecl_arg s0) (w+step) k /\nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) (w+step+k) /\
 s R_EDX=(cdecl_arg s0+(w+step)+k) mod 2^32 /\s R_EBP=(if neg then 1 else 0) /\
 decimal64_accum (s R_ESI) (s R_EDI) (decimal_value (s0 V_MEM32) (cdecl_arg s0) (w+step) k).
Definition decimal64_head s0 s:=exists w step neg k,decimal64_loop s0 w step neg k s.
Definition decimal64_consume s0 s:=exists w step neg k,decimal64_loop s0 w step neg k s /\
 decimal_digit (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k)) /\
 s R_EAX=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k)-48.
Definition decimal64_finish s0 s:=decimal64_frame s0 s /\exists w step neg k,
 decimal_outcome (s0 V_MEM32) (cdecl_arg s0) w step neg k /\s R_EBP=(if neg then 1 else 0) /\
 decimal64_accum (s R_ESI) (s R_EDI) (decimal_value (s0 V_MEM32) (cdecl_arg s0) (w+step) k).
Definition decimal64_prepop s0 s:=decimal64_frame s0 s /\exists w step neg k,
 decimal_outcome (s0 V_MEM32) (cdecl_arg s0) w step neg k /\
 s R_ESI<2^32 /\s R_EDI<2^32 /\
 decimal_pair (s R_ESI) (s R_EDI)=decimal_result 64 (s0 V_MEM32) (cdecl_arg s0) w step neg k.
Definition decimal64_reference s0:=s0[V_MEM32:=save4_registers s0].
Definition decimal64_post s0 s:=exists w step neg k,
 decimal_outcome (s0 V_MEM32) (cdecl_arg s0) w step neg k /\
 cdecl_leaf_post (decimal64_reference s0) (s R_EAX) s /\
 decimal_pair (s R_EAX) (s R_EDX)=decimal_result 64 (s0 V_MEM32) (cdecl_arg s0) w step neg k.
Lemma decimal64_read:forall s0 j,decimal64_pre s0 ->nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) j ->
 getmem 32 LittleE 1 (save4_registers s0) (cdecl_arg s0+j)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j).
Proof.
 intros s0 j [_ SAFE] PREFIX;unfold save4_registers.
 replace (cdecl_arg s0+j) with ((cdecl_arg s0+j)+0) by (clear;lia).
 rewrite !descending_stack_read with (total:=16) (n:=1) (off:=0) by (first[apply SAFE;exact PREFIX|lia]).
 reflexivity.
Qed.
