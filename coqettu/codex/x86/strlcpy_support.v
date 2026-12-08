(* Cut states for bounded byte/word copying and the actual final strlen call. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_strings i386_binary_call i386_memory_copy.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_copy i386_truncating_memory i386_truncating_call strlcpy_i386 strlcpy_linked.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition strlcpy_limit s0:=memory_copy_count s0-1.
Definition strlcpy_frame s0 h k z s:=s V_MEM32=truncating_copy_memory s0 h k z /\s R_ESP=msub 32 (s0 R_ESP) 44 /\
 s R_EDI=s0 R_EDI /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strlcpy_cursors s0 k s:=s R_EAX=(cdecl_arg s0+k) mod 2^32 /\s R_EDX=(binary_arg2 s0+k) mod 2^32.
Definition strlcpy_prefix s0 k:=nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k.
Definition strlcpy_history k (h:option N):=match h with None=>True|Some j=>j<=k end.
Definition strlcpy_prefix_state s0 s:=exists k,k<=strlcpy_limit s0 /\0<memory_copy_count s0 /\strlcpy_frame s0 None k false s /\
 strlcpy_cursors s0 k s /\s R_ESI=strlcpy_limit s0-k /\strlcpy_prefix s0 k.
Definition strlcpy_check_state s0 s:=exists k (z:bool),k<strlcpy_limit s0 /\strlcpy_frame s0 None k z s /\
 strlcpy_cursors s0 k s /\s R_ESI=strlcpy_limit s0-k /\strlcpy_prefix s0 k /\(z=true ->getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k)=0).
Definition strlcpy_byte_setup s0 s:=exists h k (z:bool),k<=strlcpy_limit s0 /\0<memory_copy_count s0 /\strlcpy_history k h /\
 strlcpy_frame s0 h k z s /\strlcpy_cursors s0 k s /\s R_ESI=strlcpy_limit s0-k /\strlcpy_prefix s0 k /\
 (z=true ->getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k)=0).
Definition strlcpy_bytes s0 s:=exists h k (z:bool),k<=strlcpy_limit s0 /\0<memory_copy_count s0 /\strlcpy_history k h /\
 strlcpy_frame s0 h k z s /\strlcpy_cursors s0 k s /\s R_ESI=(cdecl_arg s0+strlcpy_limit s0) mod 2^32 /\strlcpy_prefix s0 k /\
 (z=true ->getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k)=0).
Definition strlcpy_word_state s0 k e s:=k<=e /\e<=strlcpy_limit s0 /\(e-k) mod 4=0 /\0<memory_copy_count s0 /\
 strlcpy_frame s0 (Some k) k false s /\strlcpy_cursors s0 k s /\s R_EBP=(binary_arg2 s0+e) mod 2^32 /\strlcpy_prefix s0 k.
Definition strlcpy_words s0 s:=exists k e,strlcpy_word_state s0 k e s /\s R_EBX=strlcpy_limit s0-k.
Definition strlcpy_word_read s0 s:=exists k e,strlcpy_word_state s0 k e s /\k+4<=e.
Definition strlcpy_word_store s0 s:=exists k e,strlcpy_word_state s0 k e s /\k+4<=e /\
 s R_EBX=getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k) /\strlcpy_prefix s0 (k+4).
Definition strlcpy_stop s0 k:=k<=strlcpy_limit s0 /\strlcpy_prefix s0 k /\(k=strlcpy_limit s0 \/getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k)=0).
Definition strlcpy_terminate s0 s:=exists h k z,0<memory_copy_count s0 /\strlcpy_stop s0 k /\strlcpy_history k h /\strlcpy_frame s0 h k z s /\strlcpy_cursors s0 k s.
Definition strlcpy_before_pic s0 s:=exists h k,strlcpy_stop s0 k /\strlcpy_history k h /\
 strlcpy_frame s0 h k (negb (memory_copy_count s0=?0)) s /\s R_ESI=k /\s R_EDX=(binary_arg2 s0+k) mod 2^32.
(* Entry/count, actual PIC/strlen call and final restoration invariants. *)
Lemma strlcpy_limit_bound:forall s0,strlcpy_limit s0<2^32.
Proof. intro s0;pose proof (memory_copy_count_bound s0);unfold strlcpy_limit;lia. Qed.
Lemma strlcpy_written_fits:forall s0 k (z:bool),0<memory_copy_count s0 ->k<=strlcpy_limit s0 ->k+(if z then 1 else 0)<=memory_copy_count s0.
Proof. intros s0 k [] POS K;unfold strlcpy_limit in K;lia. Qed.

Definition strlcpy_saved s0 s:=strlcpy_frame s0 None 0 false s.
Definition strlcpy_initial s0 s:=strlcpy_saved s0 s /\s R_ESI=memory_copy_count s0 /\s R_EDX=binary_arg2 s0.
Definition strlcpy_word_setup s0 s:=exists k,k<strlcpy_limit s0 /\0<memory_copy_count s0 /\strlcpy_frame s0 None k false s /\
 strlcpy_cursors s0 k s /\s R_ESI=strlcpy_limit s0-k /\strlcpy_prefix s0 k /\getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k)<>0.
Definition strlcpy_pic_memory s0 h k:=setmem 32 LittleE 4
 (truncating_copy_memory s0 h k (negb (memory_copy_count s0=?0))) (msub 32 (s0 R_ESP) 48) 0x31583.
Definition strlcpy_after_pic s0 s:=exists h k,strlcpy_stop s0 k /\strlcpy_history k h /\
 s V_MEM32=strlcpy_pic_memory s0 h k /\s R_ESP=msub 32 (s0 R_ESP) 44 /\s R_EDI=s0 R_EDI /\
 s R_ESI=k /\s R_EDX=(binary_arg2 s0+k) mod 2^32 /\s R_EBX=0x31583 /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strlcpy_call_memory s0 h k:=setmem 32 LittleE 4 (strlcpy_pic_memory s0 h k)
 (msub 32 (s0 R_ESP) 60) ((binary_arg2 s0+k) mod 2^32).
Definition strlcpy_before_length s0 s:=exists h k,strlcpy_stop s0 k /\strlcpy_history k h /\
 s V_MEM32=strlcpy_call_memory s0 h k /\s R_ESP=msub 32 (s0 R_ESP) 60 /\s R_EDI=s0 R_EDI /\s R_ESI=k /\
 s R_EBX=0xb4f9c /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strlcpy_after_length s0 s:=exists h k rest,strlcpy_stop s0 k /\strlcpy_history k h /\
 first_nul (s0 V_MEM32) (binary_arg2 s0) (k+rest) /\s V_MEM32=truncating_copy_endmem s0 h k /\
 s R_ESP=msub 32 (s0 R_ESP) 60 /\s R_EDI=s0 R_EDI /\s R_ESI=k /\s R_EAX=rest /\
 s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strlcpy_post s0 s:=exists h k len,strlcpy_stop s0 k /\strlcpy_history k h /\first_nul (s0 V_MEM32) (binary_arg2 s0) len /\
 cdecl_leaf_post (s0[V_MEM32:=truncating_copy_endmem s0 h k]) len s /\s R_DF=s0 R_DF.
Definition strlcpy_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x314c0=>Some (s=s0)
 |0x314c7=>Some (strlcpy_saved s0 s)
 |0x314cf=>Some (strlcpy_initial s0 s)
 |0x3150c|0x31534=>Some (strlcpy_prefix_state s0 s)
 |0x3151e=>Some (strlcpy_check_state s0 s)
 |0x31523=>Some (strlcpy_word_setup s0 s)
 |0x314e8=>Some (strlcpy_byte_setup s0 s)
 |0x314ea=>Some (strlcpy_bytes s0 s)
 |0x31552=>Some (strlcpy_words s0 s)
 |0x31556=>Some (strlcpy_word_read s0 s)
 |0x31540=>Some (strlcpy_word_store s0 s)
 |0x31575=>Some (strlcpy_terminate s0 s)
 |0x3157e=>Some (strlcpy_before_pic s0 s)
 |0x31583=>Some (strlcpy_after_pic s0 s)
 |0x3158d=>Some (strlcpy_before_length s0 s)
 |0x31592=>Some (strlcpy_after_length s0 s)
 |0x3159b=>Some (strlcpy_post s0 s)
 |_=>None end|_=>None end.
Definition strlcpy_exit:=at_address 0x3159b.
