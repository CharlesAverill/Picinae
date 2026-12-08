(* Caller invariants for the original first matching environment entry. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_strings i386_byte_search i386_bounded_stringcmp.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack getenv_initial getenv_i386 getenv_compare_setup.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition getenv_initial_saved s0 m depth s:=getenv_exact_frame s0 m depth s /\s R_EDI=s0 R_EDI /\s R_ESI=s0 R_ESI /\s R_EBP=s0 R_EBP.
Definition getenv_before_search s0 s:=getenv_exact_frame s0 (getenv_m4 s0) 44 s /\s R_EDI=cdecl_arg s0 /\s R_EBX=getenv_got /\s R_ESI=s0 R_ESI /\s R_EBP=s0 R_EBP.
Definition getenv_after_search s0 s:=environment_caller_frame s0 44 s /\s R_EDI=cdecl_arg s0 /\s R_EBX=getenv_got /\
 exists n,environment_name_stop (s0 V_MEM32) (cdecl_arg s0) n /\s R_EAX=(cdecl_arg s0+n) mod 2^32.
Definition getenv_loop_data s0 n j:=environment_name (s0 V_MEM32) (cdecl_arg s0) n /\environment_vector s0<>0 /\
 environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j /\
 environment_misses (s0 V_MEM32) (cdecl_arg s0) n (environment_vector s0) j.
Definition getenv_loop s0 s:=environment_caller_frame s0 28 s /\s R_EDI=cdecl_arg s0 /\s R_EBX=getenv_got /\
 exists n j,getenv_loop_data s0 n j /\s R_EBP=n /\s R_ESI=(environment_vector s0+4*j) mod 2^32.
Definition getenv_compare_before s0 s:=exists m n j,
 environment_memory_frame s0 m /\environment_saved4 s0 m /\getenv_loop_data s0 n j /\
 environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 /\
 getenv_exact_frame s0 (getenv_compare_m3 s0 m n (environment_entry (s0 V_MEM32) (environment_vector s0) j)) 44 s /\
 s R_EDI=cdecl_arg s0 /\s R_EBX=getenv_got /\s R_EBP=n /\s R_ESI=(environment_vector s0+4*j) mod 2^32.
Definition getenv_compare_after s0 s:=environment_caller_frame s0 44 s /\s R_EDI=cdecl_arg s0 /\s R_EBX=getenv_got /\
 exists n j,getenv_loop_data s0 n j /\environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 /\
 s R_EBP=n /\s R_ESI=(environment_vector s0+4*j) mod 2^32 /\
 bounded_byte_string_result (s0 V_MEM32) (cdecl_arg s0) (environment_entry (s0 V_MEM32) (environment_vector s0) j) n (s R_EAX).
Definition getenv_advance s0 s:=environment_caller_frame s0 28 s /\s R_EDI=cdecl_arg s0 /\s R_EBX=getenv_got /\
 exists n j,getenv_loop_data s0 n (j+1) /\s R_EBP=n /\s R_ESI=(environment_vector s0+4*j) mod 2^32.
Definition getenv_restoring s0 s:=environment_caller_frame s0 28 s /\
 environment_result (s0 V_MEM32) (cdecl_arg s0) (environment_vector s0) (s R_EAX).
Definition getenv_null s0 s:=environment_caller_frame s0 28 s /\environment_result (s0 V_MEM32) (cdecl_arg s0) (environment_vector s0) 0.
Definition getenv_post s0 s:=environment_memory_frame s0 (s V_MEM32) /\
 cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) (s R_EAX) s /\
 environment_result (s0 V_MEM32) (cdecl_arg s0) (environment_vector s0) (s R_EAX).
(* Both real callee returns join explicit caller invariants. *)
Definition getenv_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x501d7=>Some (s=s0)
 |0x501db=>Some (getenv_initial_saved s0 (getenv_m1 s0) 16 s)
 |0x501e0=>Some (getenv_initial_saved s0 (getenv_m2 s0) 16 s /\s R_EBX=0x501e0)
 |0x501f0=>Some (getenv_before_search s0 s)
 |0x501f5=>Some (getenv_after_search s0 s)
 |0x5020f=>Some (getenv_null s0 s)
 |0x50211=>Some (getenv_restoring s0 s)
 |0x50218=>Some (getenv_post s0 s)
 |0x50219=>Some (getenv_advance s0 s)
 |0x5021c=>Some (getenv_loop s0 s)
 |0x50228=>Some (getenv_compare_before s0 s)
 |0x5022d=>Some (getenv_compare_after s0 s)
 |_=>None end|_=>None end.
Definition getenv_exit:=at_address 0x50218.
