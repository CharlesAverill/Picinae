(* Actual CLD, reconstructed dest return value and both saved register restores. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_memory_copy.
From Picinae.coqettu.codex.x86 Require Import memmove_i386 i386_array_segments i386_memory_move memmove_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma memmove_return_cursor:forall p,p<2^32 ->(1+msub 32 p 1)mod 2^32=p.
Proof. intros p PB;rewrite N.add_comm,msub_add,N.mod_small by exact PB;reflexivity. Qed.
Lemma memmove_restore_segment:forall s0 s,memory_move_pre s0 ->memmove_done s0 s ->forall t,
 nextinv' memmove_i386(memmove_invs s0)memmove_exit false((Addr 0x75e12,s)::t).
Proof.
 intros s0 s PRE[BACK(MEM & SP & BX & BP & RD & WR & DF & CX & SI & DI)]t.
 pose proof(proj1 PRE)as MDL;pose proof(MDL R_ESP 32 eq_refl)as SPB.
 pose proof(memory_move_reverse_saved_slot s0(memory_copy_count s0)8 PRE ltac:(clear;lia)ltac:(clear;lia))as SDI.
 pose proof(memory_move_reverse_saved_slot s0(memory_copy_count s0)4 PRE ltac:(clear;lia)ltac:(clear;lia))as SSI.
 rewrite(save_si_di_load_di s0(MDL R_EDI 32 eq_refl))in SDI;rewrite(save_si_di_load_si s0(MDL R_ESI 32 eq_refl))in SSI.
 assert(DB:cdecl_arg s0<2^32)by(unfold cdecl_arg;apply getmem_bound).
 assert(FWD:(memory_copy_count s0<=?msub 32(cdecl_arg s0)(binary_arg2 s0))=false)by(apply N.leb_gt;exact BACK).
 repeat array_segment_step;unfold memmove_post,cdecl_leaf_post,cdecl_leaf_frame,memory_move_reference;psimpl;elimstore;psimpl.
 unfold memory_move_memory;rewrite FWD,SDI,SSI;rewrite ?(N.mod_small _ _ SPB).
 repeat split;first[reflexivity|assumption|apply memmove_return_cursor;exact DB].
Qed.
