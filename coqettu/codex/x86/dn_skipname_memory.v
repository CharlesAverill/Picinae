(* Saved EBX and original bounded-message byte reads for the DNS skipper. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_binary_call i386_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition dns_skip_pre s0:=models x86typctx s0 /\forall a,cdecl_arg s0<=a<binary_arg2 s0 ->
 ~overlap 32 (msub 32 (s0 R_ESP) 4) 4 a 1.
Lemma dns_skip_original_byte:forall s0 k,dns_skip_pre s0 ->cdecl_arg s0+k<binary_arg2 s0 ->
 getmem 32 LittleE 1 (save_ebx_memory s0) (cdecl_arg s0+k)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k).
Proof.
 intros s0 k PRE IN;unfold save_ebx_memory;apply getmem_noverlap;apply noverlap_symmetry;apply (proj2 PRE);split;[clear;lia|exact IN].
Qed.
Lemma dns_skip_saved_argument1:forall s0,
 getmem 32 LittleE 4 (save_ebx_memory s0) (4+s0 R_ESP)=cdecl_arg s0.
Proof. intro;apply save_ebx_stack_word;clear;lia. Qed.
Lemma dns_skip_saved_argument2:forall s0,
 getmem 32 LittleE 4 (save_ebx_memory s0) (8+s0 R_ESP)=binary_arg2 s0.
Proof. intro;apply save_ebx_stack_word;clear;lia. Qed.
Lemma dns_skip_saved_ra:forall s0,
 getmem 32 LittleE 4 (save_ebx_memory s0) (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
 intro;pose proof (save_ebx_stack_word s0 0 ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;exact RA.
Qed.
