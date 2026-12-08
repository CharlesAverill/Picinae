(* One-saved-register i386 decimal-parser frames, cursors and original input. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_bits.
From Picinae.coqettu.codex.x86 Require Import i386_decimal.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition decimal32_pre s0:=models x86typctx s0 /\forall j,nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) j ->
 ~overlap 32 (msub 32 (s0 R_ESP) 4) 4 (cdecl_arg s0+j) 1.
Definition decimal32_frame s0 s:=s V_MEM32=save_ebx_memory s0 /\s R_ESP=msub 32 (s0 R_ESP) 4 /\
 s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE.
Definition decimal32_header s0 w step neg:=decimal_spaces (s0 V_MEM32) (cdecl_arg s0) w /\
 ~decimal_space (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)) /\decimal_sign (s0 V_MEM32) (cdecl_arg s0) w step neg.
Definition decimal32_spaces s0 s:=decimal32_frame s0 s /\exists w,
 decimal_spaces (s0 V_MEM32) (cdecl_arg s0) w /\nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) w /\s R_EDX=(cdecl_arg s0+w) mod 2^32.
Definition decimal32_sign s0 s:=decimal32_frame s0 s /\exists w,
 decimal_spaces (s0 V_MEM32) (cdecl_arg s0) w /\nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) w /\
 ~decimal_space (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)) /\s R_EDX=(cdecl_arg s0+w) mod 2^32 /\
 s R_ECX=scast 8 32 (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+w)).
Definition decimal32_start s0 s:=decimal32_frame s0 s /\exists w step neg,
 decimal32_header s0 w step neg /\nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) (w+step) /\
 s R_EDX=(cdecl_arg s0+(w+step)) mod 2^32 /\s R_EBX=(if neg then 1 else 0).
Definition decimal32_loop s0 w step neg k s:=decimal32_frame s0 s /\decimal32_header s0 w step neg /\
 decimal_digits (s0 V_MEM32) (cdecl_arg s0) (w+step) k /\nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) (w+step+k) /\
 s R_EDX=(cdecl_arg s0+(w+step)+k) mod 2^32 /\s R_EBX=(if neg then 1 else 0) /\
 s R_EAX=msub 32 0 (decimal_value (s0 V_MEM32) (cdecl_arg s0) (w+step) k).
Definition decimal32_head s0 s:=exists w step neg k,decimal32_loop s0 w step neg k s.
Definition decimal32_consume s0 s:=exists w step neg k,decimal32_loop s0 w step neg k s /\
 decimal_digit (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k)) /\
 s R_ECX=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(w+step)+k)-48.
Definition decimal32_finish s0 s:=decimal32_frame s0 s /\exists w step neg k,
 decimal_outcome (s0 V_MEM32) (cdecl_arg s0) w step neg k /\s R_EBX=(if neg then 1 else 0) /\
 s R_EAX=msub 32 0 (decimal_value (s0 V_MEM32) (cdecl_arg s0) (w+step) k).
Definition decimal32_prepop s0 s:=decimal32_frame s0 s /\exists w step neg k,
 decimal_outcome (s0 V_MEM32) (cdecl_arg s0) w step neg k /\s R_EAX=decimal_result 32 (s0 V_MEM32) (cdecl_arg s0) w step neg k.
Definition decimal32_post s0 s:=exists w step neg k,
 decimal_outcome (s0 V_MEM32) (cdecl_arg s0) w step neg k /\
 cdecl_leaf_post (save_ebx_reference s0) (decimal_result 32 (s0 V_MEM32) (cdecl_arg s0) w step neg k) s.
Lemma decimal32_read:forall s0 j,decimal32_pre s0 ->nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) j ->
 getmem 32 LittleE 1 (save_ebx_memory s0) (cdecl_arg s0+j)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j).
Proof.
 intros s0 j [_ SAFE] PREFIX;unfold save_ebx_memory;apply getmem_noverlap;apply noverlap_symmetry;apply SAFE;exact PREFIX.
Qed.
Lemma decimal_sign_nonzero_prefix:forall m p w step neg,nonzero_prefix m p w ->decimal_sign m p w step neg ->
 nonzero_prefix m p (w+step).
Proof.
 intros m p w step neg PREFIX SIGN;destruct SIGN as [(STEP & NEG & PLUS & MINUS)|[(STEP & NEG & PLUS)|(STEP & NEG & MINUS)]];
 subst step;[rewrite N.add_0_r;exact PREFIX| |];apply prefix_advance1;[exact PREFIX| |exact PREFIX|];
 rewrite getmem_mod_l;rewrite ?PLUS,?MINUS;discriminate.
Qed.
