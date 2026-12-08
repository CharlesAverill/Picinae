(* dn_skipname -- musl i386, original encoded-name skip and ABI return

 SPECIFICATION
 int dn_skipname(const unsigned char *name,const unsigned char *end);
 Return the encoded byte count through a zero octet or a two-byte compression
 marker; return the32-bit -1 representation on a failed length/end check.
 The exact parser relation is derived from the assigned ELF: nonzero ordinary
 octets below192 advance by octet+1 only after the actual signed room test;
 octets192..255 stop after two bytes. Compression targets are not traversed.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x57262/global0x67262,RET0x672a8,image base0x10000,28 instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original name/end words atESP+4/+8; declared architectural register widths.
 Original bytes in[name,end) avoid the four-byte savedBX slot. No caller label
 path, successful stop, valid-label-class, signed-positive size, alignment or
 DF0 premise. Empty/reversed ranges require no message reads. Every octet and
 the actual signed remaining-span comparison are covered. Execution derives
 the original label path and first zero/pointer/failure outcome. Exact memory
 is one savedBX word; preserve full ABI/permissions/arbitrarytypedDF and pop
 originalRA atRET. Partial correctness in every containing program; no claim
 of termination or concrete access success.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_termios_speed i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import dn_skipname_i386 i386_dns_skip dn_skipname_memory dn_skipname_support dn_skipname_basic_paths dn_skipname_scan_paths dn_skipname_class_paths dn_skipname_label_paths dn_skipname_pointer_paths.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem dn_skipname_correct_local:forall s0 (PRE0:dns_skip_pre s0) t xs (ENTRY:startof t xs=(Addr 0x67262,s0)),
 satisfies_all dn_skipname_i386 (dn_skipname_invs s0) dn_skipname_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE PRE0;destruct_inv 32 PRE.
   all: try solve [subst s;apply dns_skip_entry_segment].
   all: eauto using dns_skip_cursor_segment,dns_skip_load_segment,dns_skip_class_segment,
    dns_skip_label_segment,dns_skip_pointer_segment,dns_skip_failure_segment,dns_skip_restore_segment.
Qed.
Theorem dn_skipname_correct:forall prog (EXT:prog_subset dn_skipname_i386 prog) s0 (PRE0:dns_skip_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x67262,s0)),satisfies_all prog (dn_skipname_invs s0) dn_skipname_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold dn_skipname_invs,dn_skipname_i386 in *;destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply dn_skipname_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem dn_skipname_returns:forall prog (EXT:prog_subset dn_skipname_i386 prog) s0 (PRE0:dns_skip_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x672a8,s)=(Addr 0x67262,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x672a8,s)::t)) (UT:unterminated dn_skipname_exit t),
 exists value,dns_skip_result (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) value /\
 cdecl_returned (save_ebx_reference s0) value x s' /\s' R_DF=s0 R_DF /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (dn_skipname_correct prog EXT s0 PRE0 t (Addr 0x672a8,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (dns_skip_post s0 s) in INV;destruct INV as (value & POST & DF & RESULT).
 assert (LOOK:prog s 0x672a8=Some (1,i386_ret)) by (apply EXT;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x672a8 _ _ s x s' LOOK POST STEP) as RETURN.
 exists value;split;[exact RESULT|];split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x672a8 s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;unfold save_ebx_reference in PC;simpl_stores in PC;rewrite dns_skip_saved_ra in PC;exact PC.
Qed.
