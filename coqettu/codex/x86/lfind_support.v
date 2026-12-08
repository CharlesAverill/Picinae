(* First-match scan states and actual callback frames for lfind. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_array_search i386_array_callback i386_linear_search lsearch_memory lfind_memory lfind_initial lfind_world lfind_program.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Definition lfind_registers s0 k depth s:=s R_ESP=msub 32(s0 R_ESP)depth /\s R_EDI=k /\s R_ESI=linear_count s0 /\s R_EBP=linear_element s0 k /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition lfind_running s0 k depth s:=lfind_world s0(s V_MEM32) /\lfind_registers s0 k depth s.
Definition lfind_loop s0 order s:=exists k,linear_scan order(linear_count s0)k /\lfind_running s0 k 28 s.
Definition lfind_advance s0 order s:=exists k,linear_scan order(linear_count s0)(k+1) /\k<linear_count s0 /\lfind_running s0 k 28 s.
Definition lfind_ready s0 order s:=exists k,linear_scan order(linear_count s0)k /\k<linear_count s0 /\lfind_running s0 k 28 s.
Definition lfind_push1 s0 k seed:=setmem 32 LittleE 4 seed(msub 32(s0 R_ESP)40)(linear_element s0 k).
Definition lfind_push2 s0 k seed:=setmem 32 LittleE 4(lfind_push1 s0 k seed)(msub 32(s0 R_ESP)44)(cdecl_arg s0).
Definition lfind_call_memory s0 k seed:=setmem 32 LittleE 4(lfind_push2 s0 k seed)(msub 32(s0 R_ESP)48)0x6e17d.
Definition lfind_call_frame s0 k seed depth s:=s V_MEM32=lfind_call_memory s0 k seed /\lfind_registers s0 k depth s /\s R_EBX=linear_element s0 k.
Definition lfind_callsite s0 order s:=exists k seed,linear_scan order(linear_count s0)k /\k<linear_count s0 /\lfind_world s0 seed /\s V_MEM32=lfind_push2 s0 k seed /\lfind_registers s0 k 44 s /\s R_EBX=linear_element s0 k.
Definition lfind_compared s0 order s:=exists k value,linear_scan order(linear_count s0)k /\k<linear_count s0 /\lfind_running s0 k 44 s /\s R_EBX=linear_element s0 k /\s R_EAX=value /\comparison_word(order k)value.
Definition lfind_exhausted s0 order s:=linear_scan order(linear_count s0)(linear_count s0) /\lfind_running s0(linear_count s0)28 s.
Definition lfind_restore s0 order s:=exists value,linear_first_result order(linear_count s0)(binary_arg2 s0)(linear_width s0)value /\lfind_world s0(s V_MEM32) /\s R_EBX=value /\s R_ESP=msub 32(s0 R_ESP)28 /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition lfind_post s0 order s:=exists value,linear_first_result order(linear_count s0)(binary_arg2 s0)(linear_width s0)value /\lfind_world s0(s V_MEM32) /\cdecl_leaf_post(s0[V_MEM32:=s V_MEM32])value s /\s R_DF=s0 R_DF.
Definition lfind_invs s0 order(t:trace):option Prop:=match t with(Addr a,s)::_=>match a with
 |0x6e14f=>Some(s=s0)|0x6e158=>Some(lfind_initialized s0 s)|0x6e16b=>Some(lfind_loop s0 order s)
 |0x6e164=>Some(lfind_advance s0 order s)|0x6e16f=>Some(lfind_ready s0 order s)
 |0x6e179=>Some(lfind_callsite s0 order s)|0x6e17d=>Some(lfind_compared s0 order s)
 |0x6e186=>Some(lfind_exhausted s0 order s)|0x6e188=>Some(lfind_restore s0 order s)
 |0x6e191=>Some(lfind_post s0 order s)|_=>None end|_=>None end.
Definition lfind_exit:=at_address 0x6e191.
