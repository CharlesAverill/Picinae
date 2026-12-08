(* Actual second-call copied zero speed, original pointer and exact result frame. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_unary_call i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed cfsetspeed_memory cfsetspeed_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma cfsetspeed_second_args:forall s0 sc,unary_frame s0 (cfsetspeed_m8 s0) 48 sc ->cdecl_arg sc=cdecl_arg s0 /\termios_speed sc=0.
Proof.
 intros s0 sc (MEM & SP & SI & DI & BP & RD & WR);unfold cdecl_arg at 1;unfold termios_speed,binary_arg2 at 1;rewrite MEM,SP;psimpl.
 unfold cfsetspeed_m8,cfsetspeed_m7;split;rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia).
 - apply N.mod_small;unfold cdecl_arg;apply getmem_bound.
 - reflexivity.
Qed.
Lemma cfsetspeed_second_frame:forall s0,unary_frame s0 (cfsetspeed_m8 s0) 48 (cfsetspeed_second_child s0).
Proof. intros;unfold unary_frame,cfsetspeed_second_child;psimpl;repeat split;reflexivity. Qed.
Lemma cfsetspeed_second_valid:forall s0 sc,unary_frame s0 (cfsetspeed_m8 s0) 48 sc ->termios_speed_valid sc.
Proof. intros s0 sc F;unfold termios_speed_valid;rewrite (proj2 (cfsetspeed_second_args s0 sc F));reflexivity. Qed.
Lemma cfsetspeed_second_pre:forall s0 sc,cfsetspeed_pre s0 ->termios_speed_valid s0 ->models x86typctx sc ->unary_frame s0 (cfsetspeed_m8 s0) 48 sc ->termios_set_pre sc.
Proof.
 intros s0 sc PRE VALID MDL F;pose proof (cfsetspeed_second_args s0 sc F) as [P V].
 pose proof (cfsetspeed_second_valid s0 sc F) as GOOD.
 split;[exact MDL|];split.
 - intro BAD;exfalso;apply BAD;exact GOOD.
 - intro G;rewrite P,(proj1 (proj2 F));apply noverlap_symmetry;apply cfsetspeed_protected_slot;[apply (proj1 (proj2 PRE));exact VALID|clear;lia].
Qed.
Lemma cfsetspeed_second_callee_memory:forall s0 sc,unary_frame s0 (cfsetspeed_m8 s0) 48 sc ->termios_endmem true sc 0x76cfc=cfsetspeed_second_memory s0.
Proof.
 intros s0 sc F;pose proof (cfsetspeed_second_args s0 sc F) as [P V];pose proof (cfsetspeed_second_args s0 _ (cfsetspeed_second_frame s0)) as [P0 V0].
 pose proof (proj2 (termios_speed_bad_false sc) (cfsetspeed_second_valid s0 sc F)) as BAD.
 pose proof (proj2 (termios_speed_bad_false _) (cfsetspeed_second_valid s0 _ (cfsetspeed_second_frame s0))) as BAD0.
 unfold cfsetspeed_second_memory,termios_endmem;rewrite BAD,BAD0.
 unfold termios_success_memory,termios_input_flags,termios_cflag;rewrite P,V,P0,V0,(proj1 F);unfold cfsetspeed_second_child;psimpl;reflexivity.
Qed.
Lemma cfsetspeed_second_form:forall s0,cfsetspeed_second_memory s0=
 setmem 32 LittleE 4 (cfsetspeed_m8 s0) (8+cdecl_arg s0) (termios_input_flags (cfsetspeed_second_child s0)).
Proof.
 intro s0;pose proof (cfsetspeed_second_args s0 _ (cfsetspeed_second_frame s0)) as [P V].
 pose proof (proj2 (termios_speed_bad_false _) (cfsetspeed_second_valid s0 _ (cfsetspeed_second_frame s0))) as BAD.
 unfold cfsetspeed_second_memory,termios_endmem;rewrite BAD;unfold termios_success_memory;rewrite P;unfold cfsetspeed_second_child;psimpl;reflexivity.
Qed.
Lemma cfsetspeed_second_local:forall s0,cfsetspeed_pre s0 ->termios_speed_valid s0 ->
 getmem 32 LittleE 4 (cfsetspeed_second_memory s0) (msub 32 (s0 R_ESP) 16)=0.
Proof.
 intros s0 PRE VALID;rewrite cfsetspeed_second_form,getmem_noverlap by (apply cfsetspeed_protected_slot;[apply (proj1 (proj2 PRE));exact VALID|clear;lia]).
 unfold cfsetspeed_m8,cfsetspeed_m7,cfsetspeed_m6;rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);reflexivity.
Qed.
Lemma cfsetspeed_second_saved:forall s0,cfsetspeed_pre s0 ->termios_speed_valid s0 ->
 getmem 32 LittleE 4 (cfsetspeed_second_memory s0) (msub 32 (s0 R_ESP) 4)=s0 R_EBX.
Proof.
 intros s0 PRE VALID;rewrite cfsetspeed_second_form,getmem_noverlap by (apply cfsetspeed_protected_slot;[apply (proj1 (proj2 PRE));exact VALID|clear;lia]).
 unfold cfsetspeed_m8,cfsetspeed_m7,cfsetspeed_m6;rewrite !deep_saved_word_frame by (clear;lia).
 rewrite (cfsetspeed_first_saved s0 4 PRE ltac:(clear;lia));unfold cfsetspeed_m5,cfsetspeed_m4,cfsetspeed_m3,cfsetspeed_m2,unary_m2,unary_m1.
 rewrite !deep_saved_word_frame by (clear;lia);apply saved_ebx_load;apply (proj1 PRE);reflexivity.
Qed.
Lemma cfsetspeed_second_above:forall s0 off,cfsetspeed_pre s0 ->termios_speed_valid s0 ->off<=12 ->
 getmem 32 LittleE 4 (cfsetspeed_second_memory s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 off PRE VALID OFF;rewrite cfsetspeed_second_form,getmem_noverlap by (apply cfsetspeed_protected_above;[apply (proj1 (proj2 PRE));exact VALID|exact OFF]).
 unfold cfsetspeed_m8,cfsetspeed_m7,cfsetspeed_m6;rewrite (N.add_comm off (s0 R_ESP)),!deep_stack_word_frame by (clear - OFF;lia);rewrite N.add_comm;apply cfsetspeed_first_above;assumption.
Qed.
Lemma cfsetspeed_input_return:forall s0 sc x se,cfsetspeed_pre s0 ->termios_speed_valid s0 ->models x86typctx sc ->
 unary_frame s0 (cfsetspeed_m8 s0) 48 sc ->sc R_EBX=cfsetspeed_got ->
 cdecl_returned (sc[V_MEM32:=termios_endmem true sc 0x76cfc]) (termios_result sc) x se ->se R_DF=sc R_DF ->sc R_DF=s0 R_DF ->
 x=Addr 0x76d47 /\cfsetspeed_second_result s0 se.
Proof.
 intros s0 sc x se PRE VALID MDL F BX RETURN RDF DF.
 pose proof (cfsetspeed_second_pre s0 sc PRE VALID MDL F) as CPRE.
 pose proof (cfsetspeed_second_callee_memory s0 sc F) as MM.
 pose proof (termios_endmem_return_address true sc 0x76cfc CPRE) as RA.
 destruct F as (MEM & SP & SI & DI & BP & RD & WR);unfold cdecl_returned in RETURN;psimpl in RETURN;rewrite RA,MM,MEM,SP,BX,SI,DI,BP,RD,WR in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 unfold cfsetspeed_m8 in PC;rewrite getmem_setmem in PC by (clear;lia);split;[exact PC|].
 unfold cfsetspeed_second_result,unary_frame;rewrite MEMORY,ESP,ESI,EDI,EBP,READ,WRITE;psimpl;repeat split;first[exact EBX|exact VALID|congruence|reflexivity].
Qed.
