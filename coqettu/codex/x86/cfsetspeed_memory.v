(* Exact outer snapshots and protected termios/TLS cells for both-speed setter. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_unary_call i386_binary_call i386_memory i386_span_outer.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition cfsetspeed_got:N:=0xb4f9c.
Definition cfsetspeed_window s0:=msub 32 (s0 R_ESP) 64.
Definition cfsetspeed_protected s0 p:=~overlap 32 (cfsetspeed_window s0) 80 p 4.
Definition cfsetspeed_pre s0:=models x86typctx s0 /\
 (termios_speed_valid s0 ->cfsetspeed_protected s0 (8+cdecl_arg s0)) /\
 (~termios_speed_valid s0 ->~overlap 32 (cfsetspeed_window s0) 64 (s0 R_GS_BASE) 4 /\cfsetspeed_protected s0 (termios_errno s0)).
Definition cfsetspeed_m1:=unary_m1.
Definition cfsetspeed_m2 s0:=unary_m2 s0 0x76d0f.
Definition cfsetspeed_m3 s0:=setmem 32 LittleE 4 (cfsetspeed_m2 s0) (msub 32 (s0 R_ESP) 40) (termios_speed s0).
Definition cfsetspeed_m4 s0:=setmem 32 LittleE 4 (cfsetspeed_m3 s0) (msub 32 (s0 R_ESP) 44) (cdecl_arg s0).
Definition cfsetspeed_m5 s0:=setmem 32 LittleE 4 (cfsetspeed_m4 s0) (msub 32 (s0 R_ESP) 48) 0x76d25.
Definition cfsetspeed_first_child s0:=s0[V_MEM32:=cfsetspeed_m5 s0][R_ESP:=msub 32 (s0 R_ESP) 48][R_EBX:=cfsetspeed_got].
Definition cfsetspeed_first_memory s0:=termios_endmem false (cfsetspeed_first_child s0) 0x76cc1.
Definition cfsetspeed_m6 s0:=setmem 32 LittleE 4 (cfsetspeed_first_memory s0) (msub 32 (s0 R_ESP) 16) 0.
Definition cfsetspeed_m7 s0:=setmem 32 LittleE 4 (setmem 32 LittleE 4 (cfsetspeed_m6 s0) (msub 32 (s0 R_ESP) 40) 0) (msub 32 (s0 R_ESP) 44) (cdecl_arg s0).
Definition cfsetspeed_m8 s0:=setmem 32 LittleE 4 (cfsetspeed_m7 s0) (msub 32 (s0 R_ESP) 48) 0x76d47.
Definition cfsetspeed_second_child s0:=s0[V_MEM32:=cfsetspeed_m8 s0][R_ESP:=msub 32 (s0 R_ESP) 48][R_EBX:=cfsetspeed_got].
Definition cfsetspeed_second_memory s0:=termios_endmem true (cfsetspeed_second_child s0) 0x76cfc.
Definition cfsetspeed_memory s0:=if termios_speed_bad s0 then cfsetspeed_first_memory s0 else cfsetspeed_second_memory s0.
Lemma cfsetspeed_initial_word:forall s0 a,~overlap 32 (cfsetspeed_window s0) 64 a 4 ->
 getmem 32 LittleE 4 (cfsetspeed_m5 s0) a=getmem 32 LittleE 4 (s0 V_MEM32) a.
Proof.
 intros s0 a NO;unfold cfsetspeed_m5,cfsetspeed_m4,cfsetspeed_m3,cfsetspeed_m2,unary_m2,unary_m1,save_ebx_memory.
 assert (READ:forall m d v,4<=d ->d<=64 ->getmem 32 LittleE 4 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) v) a=getmem 32 LittleE 4 m a).
 { intros;pose proof (descending_stack_read m (s0 R_ESP) 64 d v a 4 0 4 H H0 NO ltac:(clear;lia)) as R;rewrite N.add_0_r in R;exact R. }
 rewrite !READ by (clear;lia);reflexivity.
Qed.
Lemma cfsetspeed_initial_above:forall s0 off,off<=12 ->getmem 32 LittleE 4 (cfsetspeed_m5 s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof. intros;apply cfsetspeed_initial_word;apply span_outer_above_avoids;clear - H;lia. Qed.
Lemma cfsetspeed_protected_slot:forall s0 p d,cfsetspeed_protected s0 p ->d<=64 ->~overlap 32 (msub 32 (s0 R_ESP) d) 4 p 4.
Proof.
 intros s0 p d NO D;eapply noverlap_shrink;[|exact NO];unfold cfsetspeed_window;rewrite stack_depth_difference,msub_sub by exact D.
 rewrite N.mod_small by (clear - D;lia);clear - D;lia.
Qed.
Lemma cfsetspeed_protected_above:forall s0 p off,cfsetspeed_protected s0 p ->off<=12 ->~overlap 32 (off+s0 R_ESP) 4 p 4.
Proof.
 intros s0 p off NO OFF;eapply noverlap_shrink;[|exact NO];unfold cfsetspeed_window.
 rewrite (N.add_comm off (s0 R_ESP)),msub_msub_distr,add_msub_l,mp2_add_l.
 rewrite N.mod_small by (clear - OFF;lia);clear - OFF;lia.
Qed.
Lemma cfsetspeed_first_args:forall s0 sc,unary_frame s0 (cfsetspeed_m5 s0) 48 sc ->cdecl_arg sc=cdecl_arg s0 /\termios_speed sc=termios_speed s0.
Proof.
 intros s0 sc (MEM & SP & SI & DI & BP & RD & WR);unfold cdecl_arg at 1;unfold termios_speed,binary_arg2 at 1;rewrite MEM,SP;psimpl.
 unfold cfsetspeed_m5,cfsetspeed_m4,cfsetspeed_m3;split;rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;unfold termios_speed,cdecl_arg,binary_arg2;apply getmem_bound.
Qed.
Lemma cfsetspeed_first_frame:forall s0,unary_frame s0 (cfsetspeed_m5 s0) 48 (cfsetspeed_first_child s0).
Proof. intros;unfold unary_frame,cfsetspeed_first_child;psimpl;repeat split;reflexivity. Qed.
Lemma cfsetspeed_first_valid:forall s0,termios_speed_valid (cfsetspeed_first_child s0) <->termios_speed_valid s0.
Proof. intro;unfold termios_speed_valid;rewrite (proj2 (cfsetspeed_first_args s0 _ (cfsetspeed_first_frame s0)));reflexivity. Qed.
Lemma cfsetspeed_first_bad:forall s0,termios_speed_bad (cfsetspeed_first_child s0)=termios_speed_bad s0.
Proof. intro;unfold termios_speed_bad;rewrite (proj2 (cfsetspeed_first_args s0 _ (cfsetspeed_first_frame s0)));reflexivity. Qed.
Lemma cfsetspeed_first_pre:forall s0 sc,cfsetspeed_pre s0 ->models x86typctx sc ->unary_frame s0 (cfsetspeed_m5 s0) 48 sc ->sc R_GS_BASE=s0 R_GS_BASE ->termios_set_pre sc.
Proof.
 intros s0 sc PRE MDL F GS;pose proof (cfsetspeed_first_args s0 sc F) as [P V];pose proof PRE as (_ & GOOD & BAD).
 assert (VALID:termios_speed_valid sc <->termios_speed_valid s0) by (unfold termios_speed_valid;rewrite V;reflexivity).
 split;[exact MDL|];split.
 - intros INVALID;assert (ORIG:~termios_speed_valid s0) by (intro G;apply INVALID;apply VALID;exact G).
   destruct (BAD ORIG) as [TLS ERR];split.
   + rewrite (proj1 (proj2 F)),GS;psimpl;eapply descending_stack_subregion with (total:=64);[clear;lia|clear;lia|exact TLS].
   + assert (ADDRESS:termios_errno sc=termios_errno s0).
     { unfold termios_errno;rewrite GS,(proj1 F),(cfsetspeed_initial_word s0 (s0 R_GS_BASE) TLS);reflexivity. }
     rewrite ADDRESS,(proj1 (proj2 F));apply noverlap_symmetry;apply cfsetspeed_protected_slot;[exact ERR|clear;lia].
 - intro G;rewrite P,(proj1 (proj2 F));apply noverlap_symmetry;apply cfsetspeed_protected_slot;[apply GOOD;apply VALID;exact G|clear;lia].
Qed.
Lemma termios_endmem_ext:forall input s1 s2 ra,s1 V_MEM32=s2 V_MEM32 ->s1 R_ESP=s2 R_ESP ->s1 R_GS_BASE=s2 R_GS_BASE ->cdecl_arg s1=cdecl_arg s2 ->termios_speed s1=termios_speed s2 ->termios_endmem input s1 ra=termios_endmem input s2 ra.
Proof.
 intros input s1 s2 ra MEM SP GS P V;unfold termios_endmem,termios_speed_bad;rewrite V;destruct (negb (_=?0));unfold termios_error_memory,termios_error_seed,termios_errno,termios_success_memory,termios_input_flags,termios_output_flags,termios_cflag;rewrite ?P,?V,MEM,?SP,?GS;reflexivity.
Qed.
Lemma cfsetspeed_first_callee_memory:forall s0 sc,unary_frame s0 (cfsetspeed_m5 s0) 48 sc ->sc R_GS_BASE=s0 R_GS_BASE ->termios_endmem false sc 0x76cc1=cfsetspeed_first_memory s0.
Proof.
 intros s0 sc F GS;pose proof (cfsetspeed_first_args s0 sc F) as [P V];pose proof (cfsetspeed_first_args s0 _ (cfsetspeed_first_frame s0)) as [P0 V0].
 unfold cfsetspeed_first_memory;apply termios_endmem_ext;try congruence;unfold cfsetspeed_first_child;psimpl;destruct F as (MEM & SP & SI & DI & BP & RD & WR);assumption.
Qed.
Lemma cfsetspeed_first_form:forall s0,cfsetspeed_pre s0 ->cfsetspeed_first_memory s0=
 if termios_speed_bad s0 then setmem 32 LittleE 4 (setmem 32 LittleE 4 (cfsetspeed_m5 s0) (msub 32 (s0 R_ESP) 64) 0x76cc1) (termios_errno s0) 22
 else setmem 32 LittleE 4 (cfsetspeed_m5 s0) (8+cdecl_arg s0) (termios_output_flags s0).
Proof.
 intros s0 PRE;pose proof (cfsetspeed_first_args s0 _ (cfsetspeed_first_frame s0)) as [P V].
 unfold cfsetspeed_first_memory,termios_endmem;rewrite cfsetspeed_first_bad;destruct (termios_speed_bad s0) eqn:BAD.
 - apply termios_speed_bad_true in BAD;pose proof (proj1 ((proj2 (proj2 PRE)) BAD)) as TLS.
   unfold termios_error_memory,termios_error_seed,termios_errno,cfsetspeed_first_child;psimpl.
   rewrite (cfsetspeed_initial_word s0 (s0 R_GS_BASE) TLS);reflexivity.
 - apply termios_speed_bad_false in BAD;pose proof ((proj1 (proj2 PRE)) BAD) as SAFE.
   assert (NO:~overlap 32 (cfsetspeed_window s0) 64 (8+cdecl_arg s0) 4).
   { eapply noverlap_shrink;[|exact SAFE];rewrite msub_diag;clear;lia. }
   unfold termios_success_memory,termios_output_flags,termios_cflag;rewrite P,V;unfold cfsetspeed_first_child;psimpl.
   rewrite (cfsetspeed_initial_word s0 (8+cdecl_arg s0) NO);reflexivity.
Qed.
Lemma cfsetspeed_first_saved:forall s0 d,cfsetspeed_pre s0 ->d<=60 ->
 getmem 32 LittleE 4 (cfsetspeed_first_memory s0) (msub 32 (s0 R_ESP) d)=getmem 32 LittleE 4 (cfsetspeed_m5 s0) (msub 32 (s0 R_ESP) d).
Proof.
 intros s0 d PRE D;rewrite (cfsetspeed_first_form s0 PRE);destruct (termios_speed_bad s0) eqn:BAD.
 - apply termios_speed_bad_true in BAD;destruct ((proj2 (proj2 PRE)) BAD) as [TLS SAFE].
   rewrite getmem_noverlap by (apply cfsetspeed_protected_slot;[exact SAFE|clear - D;lia]).
   rewrite deep_saved_word_frame by (clear - D;lia);reflexivity.
 - apply termios_speed_bad_false in BAD;rewrite getmem_noverlap;[reflexivity|apply cfsetspeed_protected_slot;[apply (proj1 (proj2 PRE));exact BAD|clear - D;lia]].
Qed.
Lemma cfsetspeed_first_above:forall s0 off,cfsetspeed_pre s0 ->off<=12 ->
 getmem 32 LittleE 4 (cfsetspeed_first_memory s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 off PRE OFF;rewrite (cfsetspeed_first_form s0 PRE);destruct (termios_speed_bad s0) eqn:BAD.
 - apply termios_speed_bad_true in BAD;destruct ((proj2 (proj2 PRE)) BAD) as [TLS SAFE].
   rewrite getmem_noverlap by (apply cfsetspeed_protected_above;assumption).
   rewrite (N.add_comm off (s0 R_ESP)),deep_stack_word_frame by (clear - OFF;lia);rewrite N.add_comm;apply cfsetspeed_initial_above;exact OFF.
 - apply termios_speed_bad_false in BAD;rewrite getmem_noverlap;[apply cfsetspeed_initial_above;exact OFF|apply cfsetspeed_protected_above;[apply (proj1 (proj2 PRE));exact BAD|exact OFF]].
Qed.
Lemma cfsetspeed_first_callee_result:forall s0 sc,unary_frame s0 (cfsetspeed_m5 s0) 48 sc ->termios_result sc=termios_result s0.
Proof. intros s0 sc F;unfold termios_result,termios_speed_bad;rewrite (proj2 (cfsetspeed_first_args s0 sc F));reflexivity. Qed.
