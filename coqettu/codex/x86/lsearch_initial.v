(* Actual PIC CALL/RET, register saves and GOT slot initialization.
   This preparatory segment is not a full lsearch contract. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common pc_thunk_ax_i386.
From Picinae.coqettu.codex.x86 Require Import lsearch_i386 i386_array_segments lsearch_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition lsearch_pic_program:=updateall2 lsearch_i386 pc_thunk_ax_i386.
Definition lsearch_save1 s0:=setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) (s0 R_EBP).
Definition lsearch_save2 s0:=setmem 32 LittleE 4 (lsearch_save1 s0) (msub 32 (s0 R_ESP) 8) (s0 R_EDI).
Definition lsearch_save3 s0:=setmem 32 LittleE 4 (lsearch_save2 s0) (msub 32 (s0 R_ESP) 12) (s0 R_ESI).
Definition lsearch_save4 s0:=setmem 32 LittleE 4 (lsearch_save3 s0) (msub 32 (s0 R_ESP) 16) (s0 R_EBX).
Definition lsearch_seed s0:=setmem 32 LittleE 4 (lsearch_save4 s0) (msub 32 (s0 R_ESP) 32) 0xb4f9c.
Definition lsearch_initialized s0 s:=s V_MEM32=lsearch_seed s0 /\s R_ESP=msub 32 (s0 R_ESP) 44 /\
 s R_EBP=0 /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition lsearch_initial_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x6e0d0=>Some(s=s0)|0x6e0e7=>Some(lsearch_initialized s0 s)|_=>None end|_=>None end.
Lemma lsearch_pic_welltyped:welltyped_prog x86typctx lsearch_pic_program.
Proof.
 intros s a;unfold lsearch_pic_program,updateall2,updateall.
 destruct (pc_thunk_ax_i386 s a) as [[n q]|] eqn:T.
 - pose proof (pc_thunk_ax_i386.welltyped s a) as WT;rewrite T in WT;exact WT.
 - apply lsearch_i386.welltyped.
Qed.
Lemma lsearch_initialize_segment:forall s0,models x86typctx s0 ->forall t,
 nextinv' lsearch_pic_program (lsearch_initial_invs s0) (at_address 0x6e0e7) false ((Addr 0x6e0d0,s0)::t).
Proof.
 intros s0 MDL t;pose proof (MDL R_ESP 32 eq_refl) as BOUND.
 repeat array_segment_step;unfold lsearch_initialized,lsearch_seed,lsearch_save4,lsearch_save3,lsearch_save2,lsearch_save1.
 psimpl;elimstore;psimpl;rewrite ?N.mod_small by assumption;repeat split;reflexivity.
Qed.
