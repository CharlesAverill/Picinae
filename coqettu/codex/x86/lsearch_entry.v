(* Actual entry PIC CALL/RET under the complete caller invariant map. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common.
From Picinae.coqettu.codex.x86 Require Import i386_array_segments lsearch_initial lsearch_support.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Lemma lsearch_entry_segment:forall s0 order,models x86typctx s0 ->forall t,
 nextinv' lsearch_pic_program(lsearch_invs s0 order)lsearch_exit false((Addr 0x6e0d0,s0)::t).
Proof.
 intros s0 order MDL t;pose proof(MDL R_ESP 32 eq_refl)as BOUND.
 repeat array_segment_step;unfold lsearch_initialized,lsearch_seed,lsearch_save4,lsearch_save3,lsearch_save2,lsearch_save1.
 psimpl;elimstore;psimpl;rewrite ?N.mod_small by assumption;repeat split;reflexivity.
Qed.
