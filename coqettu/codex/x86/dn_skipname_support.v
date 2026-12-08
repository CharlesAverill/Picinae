(* DNS skipper instruction cuts, original labels and exact one-word frame. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import dn_skipname_i386 i386_dns_skip dn_skipname_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition dns_skip_frame s0 s:=ebx_save_frame s0 s /\s R_DF=s0 R_DF.
Definition dns_skip_cursor s0 s:=exists k,dns_skip_frame s0 s /\s R_EAX=cdecl_arg s0+k /\s R_ECX=binary_arg2 s0 /\dns_labels (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition dns_skip_inrange s0 s:=exists k,dns_skip_frame s0 s /\s R_EAX=cdecl_arg s0+k /\s R_ECX=binary_arg2 s0 /\dns_labels (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k /\cdecl_arg s0+k<binary_arg2 s0.
Definition dns_skip_loaded s0 k s:=dns_skip_frame s0 s /\s R_EAX=cdecl_arg s0+k /\s R_ECX=binary_arg2 s0 /\
 s R_EDX=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k) /\dns_labels (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k /\
 cdecl_arg s0+k<binary_arg2 s0 /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)<>0.
Definition dns_skip_nonzero s0 s:=exists k,dns_skip_loaded s0 k s.
Definition dns_skip_label s0 s:=exists k,dns_skip_loaded s0 k s /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)<192.
Definition dns_skip_compression s0 s:=exists k,dns_skip_loaded s0 k s /\192<=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k).
Definition dns_skip_failed s0 s:=dns_skip_frame s0 s /\exists k,dns_skip_failure (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition dns_skip_restore s0 s:=exists value,dns_skip_frame s0 s /\s R_EAX=value /\dns_skip_result (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) value.
Definition dns_skip_post s0 s:=exists value,cdecl_leaf_post (save_ebx_reference s0) value s /\s R_DF=s0 R_DF /\dns_skip_result (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) value.
Definition dn_skipname_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x67262=>Some (s=s0)
 |0x6726b=>Some (dns_skip_cursor s0 s)
 |0x6726f=>Some (dns_skip_inrange s0 s)
 |0x67276=>Some (dns_skip_nonzero s0 s)
 |0x6727b=>Some (dns_skip_label s0 s)
 |0x67292=>Some (dns_skip_compression s0 s)
 |0x672a2=>Some (dns_skip_failed s0 s)
 |0x672a7=>Some (dns_skip_restore s0 s)
 |0x672a8=>Some (dns_skip_post s0 s)
 |_=>None end|_=>None end.
Definition dn_skipname_exit:=at_address 0x672a8.
Lemma dns_skip_input_bound:forall s0,cdecl_arg s0<2^32.
Proof. intro;unfold cdecl_arg;apply getmem_bound. Qed.
Lemma dns_skip_end_bound:forall s0,binary_arg2 s0<2^32.
Proof. intro;unfold binary_arg2;apply getmem_bound. Qed.
Lemma dns_skip_byte_bound:forall s0 k,getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)<256.
Proof. intros;apply getmem_bound. Qed.
