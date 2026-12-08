(* Linked span scanner, bitset and short-reject call cut states. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_memory i386_binary_call i386_calls memset_i386 memset_support memset_proof strchrnul_i386 strchrnul_support strchrnul_proof strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strcspn_linked:=updateall2 strcspn_i386 (updateall2 memset_i386 strchrnul_linked).
Lemma strcspn_linked_caller:prog_subset strcspn_i386 strcspn_linked.
Proof.
 intros s a insn H;unfold strcspn_linked,strchrnul_linked,updateall2,updateall,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strcspn_linked_search:prog_subset strchrnul_linked strcspn_linked.
Proof. intros s a insn H;unfold strcspn_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma strcspn_linked_fill:prog_subset memset_i386 strcspn_linked.
Proof.
 intros s a insn H;unfold strcspn_linked,strchrnul_linked,updateall2,updateall,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strcspn_linked_welltyped:welltyped_prog x86typctx strcspn_linked.
Proof.
 intros s a;unfold strcspn_linked,updateall2,updateall.
 destruct (strchrnul_linked s a) as [[sz q]|] eqn:C.
 - pose proof (strchrnul_linked_welltyped s a) as WT;rewrite C in WT;exact WT.
 - destruct (memset_i386 s a) as [[sz q]|] eqn:M.
   + pose proof (memset_i386.welltyped s a) as WT;rewrite M in WT;exact WT.
   + apply strcspn_i386.welltyped.
Qed.
Definition strcspn_char s0:=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0).
Definition strcspn_short s0:=strcspn_char s0=0 \/getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+1)=0.
Definition strcspn_initial s0 depth m s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\
 s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition strcspn_ready s0 s:=span_frame s0 44 s /\s R_ESI=binary_arg2 s0.
Definition strcspn_short_ready s0 s:=strcspn_ready s0 s /\s R_EAX=scast 8 32 (strcspn_char s0) /\strcspn_short s0.
Definition strcspn_short_call s0 s:=span_frame s0 60 s /\strcspn_short s0 /\
 getmem 32 LittleE 4 (s V_MEM32) (msub 32 (s0 R_ESP) 60)=cdecl_arg s0 /\
 getmem 32 LittleE 4 (s V_MEM32) (msub 32 (s0 R_ESP) 56)=scast 8 32 (strcspn_char s0).
Definition strcspn_fill_call s0 s:=span_frame s0 60 s /\s R_ESI=binary_arg2 s0 /\
 getmem 32 LittleE 4 (s V_MEM32) (msub 32 (s0 R_ESP) 60)=span_table s0 /\
 getmem 32 LittleE 4 (s V_MEM32) (msub 32 (s0 R_ESP) 56)=0 /\
 getmem 32 LittleE 4 (s V_MEM32) (msub 32 (s0 R_ESP) 52)=32.
Definition strcspn_filled s0 s:=span_frame s0 60 s /\s R_ESI=binary_arg2 s0 /\
 byte_set_rep (s V_MEM32) (span_table s0) (fun _=>False).
Definition strcspn_build s0 s:=exists r,span_frame s0 44 s /\s R_ESI=(binary_arg2 s0+r) mod 2^32 /\
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r /\byte_set_rep (s V_MEM32) (span_table s0) (reject_prefix_member (s0 V_MEM32) (binary_arg2 s0) r).
Definition strcspn_table_done s0 s:=span_frame s0 44 s /\byte_set_rep (s V_MEM32) (span_table s0) (reject_member (s0 V_MEM32) (binary_arg2 s0)).
Definition strcspn_scan s0 s:=exists k,strcspn_table_done s0 s /\s R_EAX=(cdecl_arg s0+k) mod 2^32 /\
 string_span_prefix (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition strcspn_scan_bit s0 s:=exists k,strcspn_table_done s0 s /\s R_EAX=(cdecl_arg s0+k) mod 2^32 /\
 string_span_prefix (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k /\
 s R_ECX=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k) /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)<>0.
Definition strcspn_stop s0 depth s:=exists k,span_frame s0 depth s /\s R_EAX=(cdecl_arg s0+k) mod 2^32 /\
 string_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition strcspn_prepop s0 s:=exists k,span_frame s0 44 s /\s R_EAX=k /\string_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition strcspn_post s0 s:=exists k,span_memory_frame s0 (s V_MEM32) /\
 cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) k s /\s R_DF=0 /\string_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition strcspn_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x3f440=>Some (s=s0)
 |0x3f442=>Some (strcspn_initial s0 8 (span_m1 s0) s)
 |0x3f447=>Some (strcspn_initial s0 8 (span_m2 s0) s /\s R_EBX=0x3f447)
 |0x3f454=>Some (strcspn_ready s0 s)
 |0x3f461=>Some (strcspn_short_ready s0 s)
 |0x3f469=>Some (strcspn_short_call s0 s)
 |0x3f46e=>Some (strcspn_stop s0 60 s)
 |0x3f47b=>Some (strcspn_ready s0 s)
 |0x3f487=>Some (strcspn_fill_call s0 s)
 |0x3f48c=>Some (strcspn_filled s0 s)
 |0x3f4a0=>Some (strcspn_build s0 s)
 |0x3f4e4=>Some (strcspn_table_done s0 s)
 |0x3f4c3=>Some (strcspn_scan s0 s)
 |0x3f4ca=>Some (strcspn_scan_bit s0 s)
 |0x3f4de=>Some (strcspn_stop s0 44 s)
 |0x3f475=>Some (strcspn_prepop s0 s)
 |0x3f47a=>Some (strcspn_post s0 s)
 |_=>None end|_=>None end.
Definition strcspn_exit:=at_address 0x3f47a.
