(* Actual unsigned end check and original zero/nonzero label byte load. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import dn_skipname_i386 i386_dns_skip dn_skipname_memory dn_skipname_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma dns_skip_cursor_bound:forall s0 k,dns_labels (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k ->cdecl_arg s0+k<2^32.
Proof.
 intros s0 k PATH;destruct (dns_labels_bound _ _ _ k (dns_skip_end_bound s0) PATH) as [BOUND [ZERO|LIMIT]].
 - rewrite ZERO,N.add_0_r;apply dns_skip_input_bound.
 - pose proof (dns_skip_end_bound s0) as END;clear - LIMIT END;lia.
Qed.
Lemma dns_skip_cursor_segment:forall s0 s,dns_skip_cursor s0 s ->forall t,
 nextinv dn_skipname_i386 (dn_skipname_invs s0) dn_skipname_exit false ((Addr 0x6726b,s)::t).
Proof.
 intros s0 s (k & [(MEM & SP & SI & DI & BP & RD & WR) DF] & AX & CX & PATH) t;repeat x86_step.
 - apply N.ltb_lt in BC;unfold dns_skip_inrange;exists k;split.
   + unfold dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + psimpl;elimstore;psimpl;exact (conj eq_refl (conj eq_refl (conj PATH BC))).
 - apply N.ltb_ge in BC;unfold dns_skip_failed;split.
   + unfold dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + exists k;split;[exact PATH|left;exact BC].
Qed.
Lemma dns_skip_load_segment:forall s0 s,dns_skip_pre s0 ->dns_skip_inrange s0 s ->forall t,
 nextinv dn_skipname_i386 (dn_skipname_invs s0) dn_skipname_exit false ((Addr 0x6726f,s)::t).
Proof.
 intros s0 s PRE (k & [(MEM & SP & SI & DI & BP & RD & WR) DF] & AX & CX & PATH & IN) t.
 pose proof (dns_skip_original_byte s0 k PRE IN) as BYTE.
 pose proof (dns_skip_byte_bound s0 k) as CBOUND.
 pose proof (dns_skip_saved_argument1 s0) as ARG.
 pose proof (dns_skip_end_bound s0) as END.
 repeat x86_step.
 all: rewrite BYTE in *;rewrite ?(N.mod_small _ _ CBOUND) in *.
 - apply N.eqb_eq in BC;unfold dns_skip_restore;exists (k+1);split.
   + unfold dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + split.
     * psimpl;elimstore;psimpl;rewrite ARG;replace (1+cdecl_arg s0+k) with (cdecl_arg s0+(1+k)) by (clear;lia);rewrite add_msub_l;apply N.mod_small;clear - IN END;lia.
     * left;exists k;exact (conj (conj PATH (conj IN BC)) eq_refl).
 - apply N.eqb_neq in BC;unfold dns_skip_nonzero;exists k;unfold dns_skip_loaded;split.
   + unfold dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + psimpl;elimstore;psimpl;repeat split;first[exact PATH|exact IN|exact BC|reflexivity|assumption].
Qed.
