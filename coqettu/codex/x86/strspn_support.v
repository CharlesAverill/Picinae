(* Leaf accept-span scanner: execution-derived loop and return cut states. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_strings i386_binary_call i386_byte_set i386_byte_set_machine i386_string_span.
From Picinae.coqettu.codex.x86 Require Import strspn_i386 i386_accept_span i386_accept_stack.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strspn_char s0:=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0).
Definition strspn_single s0:=strspn_char s0<>0 /\getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+1)=0.
Definition strspn_frame s0 depth s:=accept_span_memory_frame s0 (s V_MEM32) /\accept_span_saved s0 (s V_MEM32) /\s R_ESP=msub 32 (s0 R_ESP) depth /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strspn_clear_setup s0 s:=s V_MEM32=accept_span_m2 s0 /\s R_ESP=accept_span_table s0 /\s R_EAX=0 /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strspn_clear s0 s:=exists k,k+8<=32 /\k mod 8=0 /\strspn_frame s0 40 s /\s R_EAX=k /\s R_EBX=binary_arg2 s0 /\accept_table_prefix (s V_MEM32) (accept_span_table s0) k.
Definition strspn_empty_table s0 s:=strspn_frame s0 40 s /\s R_EBX=binary_arg2 s0 /\byte_set_rep (s V_MEM32) (accept_span_table s0) (fun _=>False).
Definition strspn_nonempty s0 s:=strspn_empty_table s0 s /\s R_ECX=strspn_char s0 /\strspn_char s0<>0.
Definition strspn_build s0 s:=exists r,strspn_frame s0 40 s /\s R_EBX=(binary_arg2 s0+r) mod 2^32 /\strspn_char s0<>0 /\nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r /\byte_set_rep (s V_MEM32) (accept_span_table s0) (reject_prefix_member (s0 V_MEM32) (binary_arg2 s0) r).
Definition strspn_insert s0 s:=exists r,strspn_frame s0 40 s /\s R_EBX=(binary_arg2 s0+r) mod 2^32 /\strspn_char s0<>0 /\nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r /\byte_set_rep (s V_MEM32) (accept_span_table s0) (reject_prefix_member (s0 V_MEM32) (binary_arg2 s0) r) /\s R_ECX=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+r) /\getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+r)<>0.
Definition strspn_table_done s0 s:=strspn_frame s0 40 s /\strspn_char s0<>0 /\byte_set_rep (s V_MEM32) (accept_span_table s0) (reject_member (s0 V_MEM32) (binary_arg2 s0)).
Definition strspn_scan s0 s:=exists k,strspn_table_done s0 s /\s R_EAX=(cdecl_arg s0+k) mod 2^32 /\accept_span_prefix (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition strspn_scan_bit s0 s:=exists k,strspn_table_done s0 s /\s R_EAX=(cdecl_arg s0+k) mod 2^32 /\accept_span_prefix (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k /\s R_ECX=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k) /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)<>0.
Definition strspn_single_setup s0 s:=strspn_frame s0 40 s /\strspn_single s0 /\s R_ECX=strspn_char s0.
Definition strspn_single_scan s0 s:=exists k,strspn_single_setup s0 s /\s R_EAX=(cdecl_arg s0+k) mod 2^32 /\(forall i,i<k ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+i)=strspn_char s0).
Definition strspn_single_advance s0 s:=exists k,strspn_single_setup s0 s /\s R_EAX=(cdecl_arg s0+k) mod 2^32 /\(forall i,i<k+1 ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+i)=strspn_char s0).
Definition strspn_stop s0 s:=exists k,strspn_frame s0 40 s /\s R_EAX=(cdecl_arg s0+k) mod 2^32 /\accept_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition strspn_restore s0 s:=exists k,strspn_frame s0 40 s /\s R_EAX=k /\accept_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition strspn_post s0 s:=exists k,accept_span_memory_frame s0 (s V_MEM32) /\cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) k s /\s R_DF=s0 R_DF /\accept_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition strspn_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x3f5c0=>Some (s=s0)
 |0x3f5c7=>Some (strspn_clear_setup s0 s)
 |0x3f5cb=>Some (strspn_clear s0 s)
 |0x3f5e2=>Some (strspn_empty_table s0 s)
 |0x3f5eb=>Some (strspn_nonempty s0 s)
 |0x3f600=>Some (strspn_build s0 s)
 |0x3f607=>Some (strspn_insert s0 s)
 |0x3f662=>Some (strspn_table_done s0 s)
 |0x3f643=>Some (strspn_scan s0 s)
 |0x3f64a=>Some (strspn_scan_bit s0 s)
 |0x3f631=>Some (strspn_single_setup s0 s)
 |0x3f623=>Some (strspn_single_scan s0 s)
 |0x3f620=>Some (strspn_single_advance s0 s)
 |0x3f627=>Some (strspn_stop s0 s)
 |0x3f62b=>Some (strspn_restore s0 s)
 |0x3f630=>Some (strspn_post s0 s)
 |_=>None end|_=>None end.
Definition strspn_exit:=at_address 0x3f630.
Theorem strspn_nwc:forall s1 s2,strspn_i386 s1=strspn_i386 s2.
Proof. reflexivity. Qed.
Theorem strspn_preserves_df:forall_endstates strspn_i386 (fun _ s _ s'=>s R_DF=s' R_DF).
Proof. apply noassign_prog_same;prove_noassign. Qed.
