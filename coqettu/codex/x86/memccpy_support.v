(* Execution-derived indices and cut states for conditional copying. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_byte_search i386_search_arith.
From Picinae.coqettu.codex.x86 Require Import i386_conditional_copy memccpy_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition memccpy_prefix s0 k:=nonmatching_prefix (s0 V_MEM32) (binary_arg2 s0) (conditional_copy_char s0) k.
Definition memccpy_cursors s0 k s:=s R_EAX=(cdecl_arg s0+k) mod 2^32 /\s R_EDX=(binary_arg2 s0+k) mod 2^32 /\s R_EBX=conditional_copy_char s0.
Definition memccpy_bytes s0 h k s:=k<=conditional_copy_count s0 /\conditional_copy_frame s0 h k s /\memccpy_cursors s0 k s /\s R_ESI=conditional_copy_count s0-k /\memccpy_prefix s0 k.
Definition memccpy_align s0 s:=exists k,memccpy_bytes s0 None k s.
Definition memccpy_tail s0 s:=exists h k,conditional_copy_history k h /\memccpy_bytes s0 h k s.
Definition memccpy_word_state s0 k e s:=k<=e /\e<=conditional_copy_count s0 /\(e-k) mod 4=0 /\
 conditional_copy_frame s0 (Some k) k s /\memccpy_cursors s0 k s /\s R_EBP=(binary_arg2 s0+e) mod 2^32 /\memccpy_prefix s0 k.
Definition memccpy_words s0 s:=exists k e,memccpy_word_state s0 k e s /\s R_EDI=conditional_copy_count s0-k.
Definition memccpy_word_read s0 s:=exists k e,memccpy_word_state s0 k e s /\k+4<=e.
Definition memccpy_word_store s0 s:=exists k e,memccpy_word_state s0 k e s /\k+4<=e /\
 s R_EDI=getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k) /\memccpy_prefix s0 (k+4).
Definition memccpy_hit s0 s:=exists h k,k<conditional_copy_count s0 /\conditional_copy_history k h /\
 conditional_copy_frame s0 h (k+1) s /\s R_EAX=(cdecl_arg s0+k) mod 2^32 /\memccpy_prefix s0 k /\
 getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k)=conditional_copy_char s0.
Definition memccpy_absent s0 s:=exists h,conditional_copy_history (conditional_copy_count s0) h /\
 conditional_copy_frame s0 h (conditional_copy_count s0) s /\memccpy_prefix s0 (conditional_copy_count s0).
Definition memccpy_prepop s0 s:=exists h k,k<=conditional_copy_count s0 /\conditional_copy_history k h /\conditional_copy_frame s0 h k s /\conditional_copy_stop s0 k (s R_EAX).
Definition memccpy_post s0 s:=exists h k,k<=conditional_copy_count s0 /\conditional_copy_history k h /\
 cdecl_leaf_frame (conditional_copy_reference s0 h k) s /\s R_DF=s0 R_DF /\conditional_copy_stop s0 k (s R_EAX).
Definition memccpy_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x30e00=>Some (s=s0)
 |0x30e2f=>Some (memccpy_align s0 s)
 |0x30e4a=>Some (memccpy_align s0 s)
 |0x30e91=>Some (memccpy_words s0 s)
 |0x30e95=>Some (memccpy_word_read s0 s)
 |0x30e80=>Some (memccpy_word_store s0 s)
 |0x30ec9=>Some (memccpy_tail s0 s)
 |0x30ed6=>Some (memccpy_hit s0 s)
 |0x30ed9=>Some (memccpy_prepop s0 s)
 |0x30ee1=>Some (memccpy_absent s0 s)
 |0x30ee0=>Some (memccpy_post s0 s)
 |_=>None end|_=>None end.
Definition memccpy_exit:=at_address 0x30ee0.
Lemma conditional_copy_history_advance:forall h k j,k<=j ->conditional_copy_history k h ->conditional_copy_history j h.
Proof. intros [i|] k j K H;simpl in *;[clear - K H;lia|exact I]. Qed.
Lemma memccpy_word_count_fits:forall s0 k e s,memccpy_word_state s0 k e s ->k<=conditional_copy_count s0.
Proof. intros s0 k e s (K & E & _);clear - K E;lia. Qed.
