(* Actual entry/PIC, NULL/empty paths and idempotent argument re-store. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_strings i386_span_transport.
From Picinae.coqettu.codex.x86 Require Import dirname_i386 i386_pathname i386_path_stack dirname_memory dirname_support dirname_length_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma dirname_entry_segment:forall s0 t,nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46800,s0)::t).
Proof. intros;repeat x86_step;unfold dirname_initial,path_m1;psimpl;repeat split;reflexivity. Qed.
Lemma dirname_pic_segment:forall s0 s,dirname_initial s0 (path_m1 s0) 4 s ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46801,s)::t).
Proof.
 intros s0 s (MEM & SP & SI & DI & BP & RD & WR & DF) t;repeat x86_step;unfold dirname_initial,path_m2;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma dirname_setup_segment:forall s0 s,path_pre s0 ->dirname_initial s0 (path_m2 s0 0x46806) 4 s ->s R_EBX=0x46806 ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46806,s)::t).
Proof.
 intros s0 s PRE (MEM & SP & SI & DI & BP & RD & WR & DF) BX t.
 pose proof (path_above_read s0 (path_m2 s0 0x46806) 4 (path_m2_frame s0 _) ltac:(clear;lia)) as ARG.
 change (getmem 32 LittleE 4 (path_m2 s0 0x46806) (4+s0 R_ESP)=cdecl_arg s0) in ARG;repeat x86_step;rewrite ARG in *.
 - apply N.eqb_eq in BC;unfold dirname_restore;exists path_dot;psimpl;elimstore;psimpl;split.
   + left;split;[left;exact BC|exact (conj eq_refl eq_refl)].
   + split;[apply path_m2_saved;exact (proj1 PRE)|];unfold dirname_regs;repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;unfold dirname_call_frame,dirname_regs;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma dirname_nonnull_segment:forall s0 s,path_pre s0 ->dirname_call_frame s0 (path_m2 s0 0x46806) 12 s ->cdecl_arg s0<>0 ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46817,s)::t).
Proof.
 intros s0 s PRE F NZ t;destruct F as (MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX).
 pose proof (path_input_reads s0 (path_m2 s0 0x46806) PRE NZ (path_m2_frame s0 _) 0 ltac:(intros i I;clear - I;lia)) as BYTE.
 rewrite N.add_0_r in BYTE;repeat x86_step;rewrite BYTE in *.
 - apply N.eqb_eq in BC;unfold dirname_restore;exists path_dot;psimpl;elimstore;psimpl;split.
   + left;split;[right;exact BC|exact (conj eq_refl eq_refl)].
   + split;[apply path_m2_saved;exact (proj1 PRE)|];unfold dirname_regs;repeat split;first[reflexivity|assumption].
 - apply N.eqb_neq in BC;unfold dirname_call_frame,dirname_regs;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma dirname_args_segment:forall s0 s,dirname_call_frame s0 (path_m2 s0 0x46806) 12 s ->cdecl_arg s0<>0 ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0)<>0 ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x46827,s)::t).
Proof.
 intros s0 s (MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX) NZ BYTE t;repeat x86_step.
 unfold dirname_call_frame,dirname_regs;psimpl;elimstore;psimpl;fold (path_m3 s0 0x46806).
 rewrite path_argument_restore;repeat split;first[reflexivity|assumption].
Qed.
Lemma dirname_call_segment:forall s0 s,path_pre s0 ->models x86typctx s ->dirname_call_frame s0 (path_m3 s0 0x46806) 28 s ->cdecl_arg s0<>0 ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0)<>0 ->forall t,
 nextinv dirname_linked (dirname_invs s0) dirname_exit false ((Addr 0x4682f,s)::t).
Proof.
 intros s0 s PRE MDL F NZ BYTE t;ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply dirname_linked_welltyped|];intro CMDL.
 apply dirname_strlen_call;[exact PRE|exact NZ|exact BYTE|exact CMDL|];destruct F as (MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX).
 unfold dirname_call_frame,dirname_regs,dirname_seed,path_m4;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
