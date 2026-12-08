(* Exact loaded arguments, normalized result and saved-environment transfer. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import longjmp_i386 i386_nonlocal.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition longjmp_loaded s0 s:=cdecl_leaf_frame s0 s /\s R_EAX=binary_arg2 s0 /\s R_EDX=cdecl_arg s0 /\s R_ECX=s0 R_ECX /\s R_DF=s0 R_DF.
Definition longjmp_normalized s0 s:=cdecl_leaf_frame s0 s /\s R_EAX=nonlocal_value (binary_arg2 s0) /\s R_EDX=cdecl_arg s0 /\s R_ECX=s0 R_ECX /\s R_DF=s0 R_DF.
Definition longjmp_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x6e814=>Some (s=s0)
 |0x6e81c=>Some (longjmp_loaded s0 s)
 |0x6e821=>Some (longjmp_normalized s0 s)
 |0x6e82f=>Some (longjmp_state s0 s)
 |_=>None end|_=>None end.
Definition longjmp_exit:=at_address 0x6e82f.
Lemma longjmp_entry_segment:forall s0 t,nextinv longjmp_i386 (longjmp_invs s0) longjmp_exit false ((Addr 0x6e814,s0)::t).
Proof. intros;repeat x86_step;unfold longjmp_loaded,cdecl_leaf_frame,cdecl_arg,binary_arg2;psimpl;repeat split;reflexivity. Qed.
Lemma longjmp_value_segment:forall s0 s,longjmp_loaded s0 s ->forall t,
 nextinv longjmp_i386 (longjmp_invs s0) longjmp_exit false ((Addr 0x6e81c,s)::t).
Proof.
 intros s0 s ((MEM & SP & BX & SI & DI & BP & RD & WR) & AX & DX & CX & DF) t.
 pose proof (getmem_bound 32 LittleE 4 (s0 V_MEM32) (8+s0 R_ESP)) as BOUND;fold (binary_arg2 s0) in BOUND.
 repeat x86_step;unfold longjmp_normalized,cdecl_leaf_frame;psimpl;elimstore;psimpl.
 split;[repeat split;first[reflexivity|assumption]|];split.
 - apply nonlocal_value_machine;exact BOUND.
 - repeat split;first[reflexivity|assumption].
Qed.
Lemma longjmp_restore_segment:forall s0 s,longjmp_normalized s0 s ->forall t,
 nextinv longjmp_i386 (longjmp_invs s0) longjmp_exit false ((Addr 0x6e821,s)::t).
Proof.
 intros s0 s ((MEM & SP & BX & SI & DI & BP & RD & WR) & AX & DX & CX & DF) t.
 repeat x86_step;unfold longjmp_state,jumpbuf_word;psimpl;elimstore;psimpl;rewrite ?MEM,?N.add_0_r;repeat split;first[reflexivity|assumption].
Qed.
