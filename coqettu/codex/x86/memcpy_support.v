(* Cut states for the actual byte-prefix, REPword and byte-tail copy loops. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_memory_copy i386_memory_copy_arith memcpy_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition memcpy_prefix s0:=memory_copy_prefix_count (cdecl_arg s0) (memory_copy_count s0).
Definition memcpy_words s0:=(memory_copy_count s0-memcpy_prefix s0)/4.
Definition memcpy_tail s0:=(memory_copy_count s0-memcpy_prefix s0) mod 4.
Definition memcpy_cursors s0 k s:=s R_EDI=(cdecl_arg s0+k) mod 2^32 /\s R_ESI=(binary_arg2 s0+k) mod 2^32.
Definition memcpy_saved s0 s:=s V_MEM32=save_si_di_memory s0 /\s R_ESP=msub 32 (s0 R_ESP) 8 /\
 s R_EBX=s0 R_EBX /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition memcpy_setup s0 s:=memory_copy_frame s0 0 s /\memcpy_cursors s0 0 s /\s R_ECX=memory_copy_count s0.
Definition memcpy_bytes s0 s:=exists k,k<memcpy_prefix s0 /\memory_copy_frame s0 k s /\memcpy_cursors s0 k s /\s R_ECX=memory_copy_count s0-k.
Definition memcpy_word_setup s0 s:=memory_copy_frame s0 (memcpy_prefix s0) s /\memcpy_cursors s0 (memcpy_prefix s0) s /\
 s R_ECX=memory_copy_count s0-memcpy_prefix s0.
Definition memcpy_rep s0 s:=exists j,j<=memcpy_words s0 /\memory_copy_frame s0 (memcpy_prefix s0+4*j) s /\
 memcpy_cursors s0 (memcpy_prefix s0+4*j) s /\s R_ECX=memcpy_words s0-j /\s R_EDX=memory_copy_count s0-memcpy_prefix s0.
Definition memcpy_tail_setup s0 s:=memory_copy_frame s0 (memcpy_prefix s0+4*memcpy_words s0) s /\
 memcpy_cursors s0 (memcpy_prefix s0+4*memcpy_words s0) s /\s R_ECX=0 /\s R_EDX=memory_copy_count s0-memcpy_prefix s0.
Definition memcpy_tail_loop s0 s:=exists k,memcpy_prefix s0+4*memcpy_words s0<=k /\k<memory_copy_count s0 /\
 memory_copy_frame s0 k s /\memcpy_cursors s0 k s /\s R_ECX=0 /\s R_EDX=memory_copy_count s0-k.
Definition memcpy_post s0 s:=cdecl_leaf_post (memory_copy_reference s0) (cdecl_arg s0) s /\s R_DF=0.
Definition memcpy_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x75dad=>Some (s=s0)
 |0x75daf=>Some (memcpy_saved s0 s)
 |0x75dbd=>Some (memcpy_setup s0 s)
 |0x75dca=>Some (memcpy_bytes s0 s)
 |0x75dd4=>Some (memcpy_word_setup s0 s)
 |0x75dd9=>Some (memcpy_rep s0 s)
 |0x75ddb=>Some (memcpy_tail_setup s0 s)
 |0x75de0=>Some (memcpy_tail_loop s0 s)
 |0x75de4=>Some (memory_copy_frame s0 (memory_copy_count s0) s)
 |0x75de6=>Some (memcpy_post s0 s)
 |_=>None end|_=>None end.
Definition memcpy_exit:=at_address 0x75de6.
Lemma memcpy_prefix_bound:forall s0,memcpy_prefix s0<4 /\memcpy_prefix s0<=memory_copy_count s0.
Proof. intro s0;split;[apply memory_copy_prefix_bound|apply memory_copy_prefix_fits]. Qed.
Lemma memcpy_count_decomposition:forall s0,memcpy_prefix s0+4*memcpy_words s0+memcpy_tail s0=memory_copy_count s0 /\memcpy_tail s0<4.
Proof. intro s0;apply memory_copy_four_parts;apply memory_copy_prefix_fits. Qed.
