(* Exact i386 termios speed encodings, success stores and errno error stores. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_stack i386_deep_stack i386_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition termios_speed:=binary_arg2.
Definition termios_cflag s0:=getmem 32 LittleE 4 (s0 V_MEM32) (8+cdecl_arg s0).
Definition termios_speed_valid s0:=N.land (termios_speed s0) 0xffffeff0=0.
Definition termios_speed_bad s0:=negb (N.land (termios_speed s0) 0xffffeff0=?0).
Definition termios_input_flags s0:=N.lor (N.land (termios_cflag s0) 0xeff0ffff) (N.shiftl (termios_speed s0) 16).
Definition termios_output_flags s0:=N.lor (N.land (termios_cflag s0) 0xffffeff0) (termios_speed s0).
Definition termios_errno s0:=(getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_GS_BASE)+28) mod 2^32.
Definition termios_error_seed s0 ra:=setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 16) ra.
Definition termios_error_memory s0 ra:=setmem 32 LittleE 4 (termios_error_seed s0 ra) (termios_errno s0) 22.
Definition termios_success_memory (input:bool) s0:=setmem 32 LittleE 4 (s0 V_MEM32) (8+cdecl_arg s0) (if input then termios_input_flags s0 else termios_output_flags s0).
Definition termios_endmem (input:bool) s0 ra:=if termios_speed_bad s0 then termios_error_memory s0 ra else termios_success_memory input s0.
Definition termios_result s0:=if termios_speed_bad s0 then 0xffffffff else 0.
Definition termios_set_pre s0:=models x86typctx s0 /\
 (~termios_speed_valid s0 ->~overlap 32 (msub 32 (s0 R_ESP) 16) 4 (s0 R_GS_BASE) 4 /\~overlap 32 (termios_errno s0) 4 (s0 R_ESP) 4) /\
 (termios_speed_valid s0 ->~overlap 32 (8+cdecl_arg s0) 4 (s0 R_ESP) 4).
Lemma termios_speed_bad_false:forall s0,termios_speed_bad s0=false <->termios_speed_valid s0.
Proof. intros;unfold termios_speed_bad,termios_speed_valid;rewrite Bool.negb_false_iff,N.eqb_eq;reflexivity. Qed.
Lemma termios_speed_bad_true:forall s0,termios_speed_bad s0=true <->~termios_speed_valid s0.
Proof. intros;unfold termios_speed_bad,termios_speed_valid;rewrite Bool.negb_true_iff,N.eqb_neq;reflexivity. Qed.
Lemma termios_errno_original:forall s0 ra,termios_set_pre s0 ->~termios_speed_valid s0 ->
 getmem 32 LittleE 4 (termios_error_seed s0 ra) (s0 R_GS_BASE)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_GS_BASE).
Proof.
 intros s0 ra (_ & BAD & GOOD) INVALID;unfold termios_error_seed;rewrite getmem_noverlap;[reflexivity|apply noverlap_symmetry;exact (proj1 (BAD INVALID))].
Qed.
Lemma termios_endmem_return_address:forall input s0 ra,termios_set_pre s0 ->
 getmem 32 LittleE 4 (termios_endmem input s0 ra) (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
 intros input s0 ra PRE;unfold termios_endmem;destruct (termios_speed_bad s0) eqn:BAD.
 - apply termios_speed_bad_true in BAD;unfold termios_error_memory,termios_error_seed.
   rewrite getmem_noverlap by (apply noverlap_symmetry;exact (proj2 ((proj1 (proj2 PRE)) BAD))).
   pose proof (deep_stack_word_frame (s0 V_MEM32) (s0 R_ESP) ra 16 0 ltac:(clear;lia) ltac:(clear;lia)) as RA;rewrite N.add_0_r in RA;exact RA.
 - apply termios_speed_bad_false in BAD;unfold termios_success_memory;rewrite getmem_noverlap;[reflexivity|apply noverlap_symmetry;apply (proj2 (proj2 PRE));exact BAD].
Qed.
Lemma termios_speed_bound:forall s0,termios_speed s0<2^32.
Proof. intro;unfold termios_speed,binary_arg2;apply getmem_bound. Qed.

Definition termios_frame s0 m depth s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\
 s R_EBX=s0 R_EBX /\s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\
 s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_GS_BASE=s0 R_GS_BASE /\s R_DF=s0 R_DF.
Definition termios_ready s0 s:=termios_frame s0 (s0 V_MEM32) 12 s /\s R_ECX=cdecl_arg s0 /\s R_EDX=termios_speed s0 /\termios_speed_valid s0.
Definition termios_invalid s0 s:=termios_frame s0 (s0 V_MEM32) 12 s /\~termios_speed_valid s0.
Definition termios_epilogue input s0 ra s:=termios_frame s0 (termios_endmem input s0 ra) 12 s /\s R_EAX=termios_result s0.
Definition termios_post input s0 ra s:=cdecl_leaf_post (s0[V_MEM32:=termios_endmem input s0 ra]) (termios_result s0) s /\s R_DF=s0 R_DF.
Lemma termios_return_df:forall prog ret s x s',prog s ret=Some (1,i386_ret) ->can_step prog ((x,s'),(Addr ret,s)) ->s' R_DF=s R_DF.
Proof.
 intros prog ret s x s' LOOK STEP;inversion STEP;subst;rewrite LOOK in LU;injection LU as SZ CODE;subst sz q.
 unfold i386_ret in XS;step_stmt XS;psimpl in XS;destruct XS as [[STORE JUMP] ACC];rewrite STORE;psimpl;reflexivity.
Qed.
