(* Executed label-class dispatch and signed remaining-length test. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_signed.
From Picinae.coqettu.codex.x86 Require Import dn_skipname_i386 i386_dns_skip dn_skipname_memory dn_skipname_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma dns_skip_signed_flags:forall c room,c<192 ->room<2^32 ->
 (N.land (N.shiftr (msub 32 c room) 31)
  (N.lxor (N.lxor (N.shiftr (msub 32 c room) 31) (N.shiftr room 31)) 1) mod 2 =?
  (if slt 32 (msub 32 c room) 0 then 1 else 0))=negb (slt 32 c room).
Proof.
 intros c room C R.
 assert (CB:c<2^32) by (clear - C;lia).
 assert (SMALL:(c<?2^31)=true) by (apply N.ltb_lt;clear - C;lia).
 pose proof (sub_flags_signed_compare c room CB R) as FLAGS.
 unfold sub_overflow32 in FLAGS;rewrite (word32_sign_shift c CB),SMALL,N.lxor_0_l in FLAGS.
 assert (MASK:N.land (N.shiftr (msub 32 c room) 31)
  (N.lxor (N.lxor (N.shiftr (msub 32 c room) 31) (N.shiftr room 31)) 1) mod 2=
  N.land (N.shiftr (msub 32 c room) 31)
  (N.lxor (N.lxor (N.shiftr (msub 32 c room) 31) (N.shiftr room 31)) 1)).
 { rewrite (word32_sign_shift (msub 32 c room) (msub_lt _ _ _)),(word32_sign_shift room R).
   destruct (msub 32 c room<?2^31);destruct (room<?2^31);reflexivity. }
 rewrite MASK;exact FLAGS.
Qed.
Lemma dns_skip_label_segment:forall s0 s,dns_skip_label s0 s ->forall t,
 nextinv dn_skipname_i386 (dn_skipname_invs s0) dn_skipname_exit false ((Addr 0x6727b,s)::t).
Proof.
 intros s0 s (k & ([(MEM & SP & SI & DI & BP & RD & WR) DF] & AX & CX & DX & PATH & IN & NZ) & CLASS) t.
 pose proof (dns_skip_end_bound s0) as END.
 assert (SUB:msub 32 (binary_arg2 s0) (cdecl_arg s0+k)=binary_arg2 s0-(cdecl_arg s0+k)).
 { rewrite msub_sub by (clear - IN;lia);apply N.mod_small;clear - END;lia. }
 assert (CURSOR:cdecl_arg s0+k<2^32) by (clear - IN END;lia).
 pose proof (dns_skip_signed_flags (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)) (msub 32 (binary_arg2 s0) (cdecl_arg s0+k)) CLASS (msub_lt _ _ _)) as FLAGS.
 psimpl in FLAGS;rewrite ?(N.mod_small _ _ CURSOR) in FLAGS;psimpl in FLAGS;rewrite !msub_add_distr in FLAGS.
 assert (SUB0:msub 32 (msub 32 (binary_arg2 s0) (cdecl_arg s0)) k=binary_arg2 s0-(cdecl_arg s0+k)).
 { rewrite <-msub_add_distr;exact SUB. }
 repeat x86_step.
 all: rewrite SUB0 in FLAGS.
 all: destruct (slt 32 (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)) (binary_arg2 s0-(cdecl_arg s0+k))) eqn:ROOM;cbn [negb] in FLAGS;try discriminate.
 - unfold dns_skip_failed;split.
   + unfold dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + exists k;split;[exact PATH|right;left;split;[exact IN|];split;[clear - NZ CLASS;lia|exact ROOM]].
 - pose proof (dns_label_advance_bound _ _ _ _ END IN CLASS ROOM) as [FIT BOUND].
   unfold dns_skip_cursor;exists (k+getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)+1);split.
   + unfold dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + split.
     * psimpl;elimstore;psimpl.
       replace (1+cdecl_arg s0+k+getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k))
        with (cdecl_arg s0+(k+getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)+1)) by (generalize (cdecl_arg s0) (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k));intros;clear;lia).
       apply N.mod_small;clear - FIT END;lia.
     * split;[psimpl;elimstore;psimpl;reflexivity|apply dns_labels_next;try assumption;clear - NZ CLASS;lia].
Qed.
