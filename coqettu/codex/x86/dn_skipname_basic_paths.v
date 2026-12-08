(* Actual argument loads, failed-skip result and full saved-register restore. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import dn_skipname_i386 i386_dns_skip dn_skipname_memory dn_skipname_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma dns_skip_entry_segment:forall s0 t,nextinv dn_skipname_i386 (dn_skipname_invs s0) dn_skipname_exit false ((Addr 0x67262,s0)::t).
Proof.
 intros s0 t;pose proof (dns_skip_saved_argument1 s0) as ARG1;pose proof (dns_skip_saved_argument2 s0) as ARG2.
 repeat x86_step;unfold dns_skip_cursor;exists 0;unfold dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;fold (save_ebx_memory s0).
 psimpl in ARG1;psimpl in ARG2;rewrite ?ARG1,?ARG2,?N.add_0_r;repeat split;first[reflexivity|apply dns_labels_start].
Qed.
Lemma dns_skip_failure_segment:forall s0 s,dns_skip_failed s0 s ->forall t,
 nextinv dn_skipname_i386 (dn_skipname_invs s0) dn_skipname_exit false ((Addr 0x672a2,s)::t).
Proof.
 intros s0 s [[(MEM & SP & SI & DI & BP & RD & WR) DF] [k FAILURE]] t;repeat x86_step.
 unfold dns_skip_restore;exists (2^32-1);split.
 - unfold dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
 - split;[reflexivity|right;right;exists k;exact (conj FAILURE eq_refl)].
Qed.
Lemma dns_skip_restore_segment:forall s0 s,dns_skip_pre s0 ->dns_skip_restore s0 s ->forall t,
 nextinv dn_skipname_i386 (dn_skipname_invs s0) dn_skipname_exit false ((Addr 0x672a7,s)::t).
Proof.
 intros s0 s PRE (value & [(MEM & SP & SI & DI & BP & RD & WR) DF] & AX & RESULT) t.
 pose proof (saved_ebx_load s0 ((proj1 PRE) R_EBX 32 eq_refl)) as SAVED.
 pose proof ((proj1 PRE) R_ESP 32 eq_refl) as BOUND;repeat x86_step.
 unfold dns_skip_post;exists value;unfold cdecl_leaf_post,cdecl_leaf_frame,save_ebx_reference;psimpl;elimstore;psimpl.
 rewrite SAVED,(N.mod_small _ _ BOUND);repeat split;first[exact RESULT|reflexivity|assumption].
Qed.
