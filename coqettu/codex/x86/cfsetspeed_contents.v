(* Successful c_cflag word expressed solely over original flag/speed words. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed cfsetspeed_memory cfsetspeed_second_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma cfsetspeed_second_seed_cflag:forall s0,cfsetspeed_pre s0 ->termios_speed_valid s0 ->
 getmem 32 LittleE 4 (cfsetspeed_m8 s0) (8+cdecl_arg s0)=(termios_output_flags s0) mod 2^32.
Proof.
 intros s0 PRE VALID;pose proof ((proj1 (proj2 PRE)) VALID) as SAFE.
 assert (READ:forall m d v,d<=64 ->getmem 32 LittleE 4 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) v) (8+cdecl_arg s0)=getmem 32 LittleE 4 m (8+cdecl_arg s0)).
 { intros;rewrite getmem_noverlap;[reflexivity|apply noverlap_symmetry;apply cfsetspeed_protected_slot;assumption]. }
 unfold cfsetspeed_m8,cfsetspeed_m7,cfsetspeed_m6;rewrite !READ by (clear;lia).
 rewrite (cfsetspeed_first_form s0 PRE),(proj2 (termios_speed_bad_false s0) VALID);rewrite getmem_setmem by (clear;lia);reflexivity.
Qed.
Lemma cfsetspeed_success_cflag:forall s0,cfsetspeed_pre s0 ->termios_speed_valid s0 ->
 getmem 32 LittleE 4 (cfsetspeed_memory s0) (8+cdecl_arg s0)=
 N.land ((N.lor (N.land (termios_cflag s0) 0xffffeff0) (termios_speed s0)) mod 2^32) 0xeff0ffff mod 2^32.
Proof.
 intros s0 PRE VALID;pose proof (cfsetspeed_second_args s0 _ (cfsetspeed_second_frame s0)) as [P V].
 unfold cfsetspeed_memory;rewrite (proj2 (termios_speed_bad_false s0) VALID),cfsetspeed_second_form.
 rewrite getmem_setmem by (clear;lia);unfold termios_input_flags,termios_cflag at 1;rewrite P,V.
 unfold cfsetspeed_second_child;psimpl;rewrite (cfsetspeed_second_seed_cflag s0 PRE VALID);unfold termios_output_flags,termios_cflag,termios_speed,binary_arg2;psimpl;reflexivity.
Qed.
