(* Executed two-byte compression-marker bound and returned byte count. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import dn_skipname_i386 i386_dns_skip dn_skipname_memory dn_skipname_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma dns_skip_pointer_segment:forall s0 s,dns_skip_compression s0 s ->forall t,
 nextinv dn_skipname_i386 (dn_skipname_invs s0) dn_skipname_exit false ((Addr 0x67292,s)::t).
Proof.
 intros s0 s (k & ([(MEM & SP & SI & DI & BP & RD & WR) DF] & AX & CX & DX & PATH & IN & NZ) & CLASS) t.
 pose proof (dns_skip_end_bound s0) as END.
 pose proof (dns_skip_saved_argument1 s0) as ARG.
 assert (STEP:cdecl_arg s0+k+1<2^32) by (clear - IN END;lia).
 repeat x86_step.
 all: replace (1+cdecl_arg s0+k) with (cdecl_arg s0+k+1) in * by (clear;lia).
 all: rewrite ?(N.mod_small _ _ STEP) in *.
 - apply N.ltb_lt in BC;unfold dns_skip_restore;exists (k+2);split.
   + unfold dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + split.
     * psimpl;elimstore;psimpl;rewrite ARG;replace (2+cdecl_arg s0+k) with (cdecl_arg s0+(2+k)) by (clear;lia);rewrite add_msub_l.
       rewrite N.mod_small by (clear - BC END;lia);clear;lia.
     * right;left;exists k;exact (conj (conj PATH (conj IN (conj CLASS BC))) eq_refl).
 - apply N.ltb_ge in BC;unfold dns_skip_failed;split.
   + unfold dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + exists k;split;[exact PATH|right;right;exact (conj IN (conj CLASS BC))].
Qed.
