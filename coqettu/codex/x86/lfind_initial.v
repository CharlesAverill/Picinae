(* Original register saves and zero scan index for lfind. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common.
From Picinae.coqettu.codex.x86 Require Import lfind_i386 i386_array_segments lfind_memory.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Definition lfind_save1 s0:=setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) (s0 R_EBP).
Definition lfind_save2 s0:=setmem 32 LittleE 4 (lfind_save1 s0) (msub 32 (s0 R_ESP) 8) (s0 R_EDI).
Definition lfind_save3 s0:=setmem 32 LittleE 4 (lfind_save2 s0) (msub 32 (s0 R_ESP) 12) (s0 R_ESI).
Definition lfind_save4 s0:=setmem 32 LittleE 4 (lfind_save3 s0) (msub 32 (s0 R_ESP) 16) (s0 R_EBX).
Definition lfind_seed s0:=lfind_save4 s0.
Definition lfind_initialized s0 s:=s V_MEM32=lfind_seed s0 /\s R_ESP=msub 32 (s0 R_ESP) 28 /\
 s R_EDI=0 /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition lfind_initial_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x6e14f=>Some(s=s0)|0x6e158=>Some(lfind_initialized s0 s)|_=>None end|_=>None end.
Lemma lfind_initialize_segment:forall s0 t,
 nextinv' lfind_i386(lfind_initial_invs s0)(at_address 0x6e158)false((Addr 0x6e14f,s0)::t).
Proof.
 intros;repeat array_segment_step;unfold lfind_initialized,lfind_seed,lfind_save4,lfind_save3,lfind_save2,lfind_save1.
 psimpl;elimstore;psimpl;repeat split;reflexivity.
Qed.
