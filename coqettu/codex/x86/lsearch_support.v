(* Loop invariants and actual call frames; no caller-supplied stopping index. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_calls i386_memory_copy.
From Picinae.coqettu.codex.x86 Require Import i386_array_search i386_array_callback i386_linear_search lsearch_memory lsearch_initial lsearch_world lsearch_program.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition lsearch_registers s0 k depth s:=s R_ESP=msub 32 (s0 R_ESP) depth /\s R_EBP=k /\
 s R_EDI=linear_count s0 /\s R_EBX=linear_element s0 k /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition lsearch_running s0 k depth s:=lsearch_world s0 (s V_MEM32) /\lsearch_registers s0 k depth s.
Definition lsearch_loop s0 order s:=exists k,linear_scan order (linear_count s0) k /\lsearch_running s0 k 44 s.
Definition lsearch_advance s0 order s:=exists k,linear_scan order (linear_count s0) (k+1) /\k<linear_count s0 /\lsearch_running s0 k 44 s.
Definition lsearch_ready s0 order s:=exists k,linear_scan order (linear_count s0) k /\k<linear_count s0 /\lsearch_running s0 k 44 s.
Definition lsearch_push1 s0 k seed:=setmem 32 LittleE 4 seed (msub 32 (s0 R_ESP) 56) (linear_element s0 k).
Definition lsearch_push2 s0 k seed:=setmem 32 LittleE 4 (lsearch_push1 s0 k seed) (msub 32 (s0 R_ESP) 60) (cdecl_arg s0).
Definition lsearch_call_memory s0 k seed:=setmem 32 LittleE 4 (lsearch_push2 s0 k seed) (msub 32 (s0 R_ESP) 64) 0x6e10c.
Definition lsearch_call_frame s0 k seed depth s:=s V_MEM32=lsearch_call_memory s0 k seed /\lsearch_registers s0 k depth s /\s R_ESI=linear_element s0 k.
Definition lsearch_callsite s0 order s:=exists k seed,
 linear_scan order (linear_count s0) k /\k<linear_count s0 /\lsearch_world s0 seed /\
 s V_MEM32=lsearch_push2 s0 k seed /\lsearch_registers s0 k 60 s /\s R_ESI=linear_element s0 k.
Definition lsearch_compared s0 order s:=exists k value,
 linear_scan order (linear_count s0) k /\k<linear_count s0 /\lsearch_running s0 k 60 s /\
 s R_ESI=linear_element s0 k /\s R_EAX=value /\comparison_word (order k) value.
Definition lsearch_exhausted s0 order s:=linear_scan order (linear_count s0) (linear_count s0) /\lsearch_running s0 (linear_count s0) 44 s.
Definition lsearch_insert_pre s0:=s0 R_DF=0 /\
 ~overlap 32 (lsearch_window s0) 96 (linear_element s0 (linear_count s0)) (linear_width s0) /\
 ~overlap 32 (linear_element s0 (linear_count s0)) (linear_width s0) (cdecl_arg s0) (linear_width s0) /\
 ~overlap 32 (linear_count_pointer s0) 4 (cdecl_arg s0) (linear_width s0) /\
 ~overlap 32 (linear_element s0 (linear_count s0)) (linear_width s0) (linear_count_pointer s0) 4.
Definition lsearch_copy_arg1 s0 seed:=setmem 32 LittleE 4 (linear_increment_memory s0 seed) (msub 32 (s0 R_ESP) 52) (linear_width s0).
Definition lsearch_copy_arg2 s0 seed:=setmem 32 LittleE 4 (lsearch_copy_arg1 s0 seed) (msub 32 (s0 R_ESP) 56) (cdecl_arg s0).
Definition lsearch_copy_arg3 s0 seed:=setmem 32 LittleE 4 (lsearch_copy_arg2 s0 seed) (msub 32 (s0 R_ESP) 60) (linear_element s0 (linear_count s0)).
Definition lsearch_copy_memory s0 seed:=setmem 32 LittleE 4 (lsearch_copy_arg3 s0 seed) (msub 32 (s0 R_ESP) 64) 0x6e140.
Definition lsearch_copy_frame s0 seed depth s:=s V_MEM32=lsearch_copy_memory s0 seed /\s R_ESP=msub 32 (s0 R_ESP) depth /\
 s R_EBP=linear_count s0 /\s R_EDI=linear_count s0 /\s R_EBX=0xb4f9c /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition lsearch_copy_site s0 order s:=linear_prefix order (linear_count s0) /\exists seed,
 lsearch_world s0 seed /\s V_MEM32=lsearch_copy_arg3 s0 seed /\s R_ESP=msub 32 (s0 R_ESP) 60 /\
 s R_EBP=linear_count s0 /\s R_EDI=linear_count s0 /\s R_EBX=0xb4f9c /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition lsearch_effects s0 order value m:=
 (exists k,k<linear_count s0 /\linear_prefix order k /\order k=Eq /\value=linear_element s0 k /\lsearch_world s0 m) \/
 (linear_prefix order (linear_count s0) /\value=linear_element s0 (linear_count s0) /\exists seed sc,
 lsearch_world s0 seed /\lsearch_copy_frame s0 seed 64 sc /\memory_copy_pre sc /\m=memory_copy_memory sc (linear_width s0)).
Definition lsearch_final_memory s0 m:=lsearch_saved s0 m /\lsearch_arguments s0 m.
Definition lsearch_restore s0 order s:=exists value,lsearch_effects s0 order value (s V_MEM32) /\lsearch_final_memory s0 (s V_MEM32) /\
 s R_ESI=value /\s R_ESP=msub 32 (s0 R_ESP) 44 /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition lsearch_after_copy s0 order s:=exists value,lsearch_effects s0 order value (s V_MEM32) /\lsearch_final_memory s0 (s V_MEM32) /\
 s R_EAX=value /\s R_ESP=msub 32 (s0 R_ESP) 60 /\s R_EBP=linear_count s0 /\s R_EDI=linear_count s0 /\
 s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition lsearch_post s0 order s:=exists value,lsearch_effects s0 order value (s V_MEM32) /\lsearch_final_memory s0 (s V_MEM32) /\
 cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) value s /\s R_DF=s0 R_DF.
Definition lsearch_invs s0 order (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x6e0d0=>Some(s=s0)|0x6e0e7=>Some(lsearch_initialized s0 s)
 |0x6e0fa=>Some(lsearch_loop s0 order s)|0x6e0f3=>Some(lsearch_advance s0 order s)
 |0x6e0fe=>Some(lsearch_ready s0 order s)|0x6e108=>Some(lsearch_callsite s0 order s)
 |0x6e10c=>Some(lsearch_compared s0 order s)|0x6e115=>Some(lsearch_exhausted s0 order s)
 |0x6e13b=>Some(lsearch_copy_site s0 order s)|0x6e140=>Some(lsearch_after_copy s0 order s)
 |0x6e145=>Some(lsearch_restore s0 order s)|0x6e14e=>Some(lsearch_post s0 order s)
 |_=>None end|_=>None end.
Definition lsearch_exit:=at_address 0x6e14e.
