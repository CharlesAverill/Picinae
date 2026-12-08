(* Original pathname reads and trimmed-suffix protection of the caller ABI. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_strings i386_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_pathname i386_path_stack.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition basename_seed s0:=path_m4 s0 0x46786 0x467b4.
Definition basename_trim s0 m n r:=first_nul (s0 V_MEM32) (cdecl_arg s0) n /\1<=r<=n /\
 path_slash_suffix (s0 V_MEM32) (cdecl_arg s0) n r /\path_trimmed (basename_seed s0) m (cdecl_arg s0) n r.
Definition basename_result s0 ret m:=
 ((cdecl_arg s0=0 \/getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0)=0) /\ret=path_dot /\m=path_m2 s0 0x46786) \/
 (cdecl_arg s0<>0 /\exists n r b,basename_trim s0 m n r /\
  (r=1 \/getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(r-1))<>47) /\
  path_component (s0 V_MEM32) (cdecl_arg s0) r b /\ret=(cdecl_arg s0+b) mod 2^32).
Lemma basename_suffix_slot:forall s0 n r d,path_pre s0 ->cdecl_arg s0<>0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) n ->r<=n ->d<=32 ->
 ~overlap 32 (cdecl_arg s0+r) (n-r) (msub 32 (s0 R_ESP) d) 4.
Proof.
 intros s0 n r d PRE NZ FIRST R D (u & v & U & V & EQ).
 assert (PREFIX:nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) (r+u)).
 { intros j J;apply (proj1 (proj2 FIRST));clear - R U J;lia. }
 pose proof (path_protected_slot s0 _ _ d ((proj2 PRE) NZ (r+u) PREFIX) D) as NO.
 apply NO;exists v,0;split;[exact V|];split;[clear;lia|].
 rewrite N.add_0_r,N.add_assoc;symmetry;exact EQ.
Qed.
Lemma basename_suffix_above:forall s0 n r off,path_pre s0 ->cdecl_arg s0<>0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) n ->r<=n ->off<=12 ->
 ~overlap 32 (cdecl_arg s0+r) (n-r) (off+s0 R_ESP) 4.
Proof.
 intros s0 n r off PRE NZ FIRST R OFF (u & v & U & V & EQ).
 assert (PREFIX:nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) (r+u)).
 { intros j J;apply (proj1 (proj2 FIRST));clear - R U J;lia. }
 pose proof (path_protected_above s0 _ _ off ((proj2 PRE) NZ (r+u) PREFIX) OFF) as NO.
 apply NO;exists v,0;split;[exact V|];split;[clear;lia|].
 rewrite N.add_0_r,N.add_assoc;symmetry;exact EQ.
Qed.
Lemma basename_trim_slot:forall s0 m n r d,path_pre s0 ->cdecl_arg s0<>0 ->basename_trim s0 m n r ->d<=32 ->
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d)=getmem 32 LittleE 4 (basename_seed s0) (msub 32 (s0 R_ESP) d).
Proof.
 intros s0 m n r d PRE NZ (FIRST & RANGE & SUFFIX & FRAME & ZERO) D;apply FRAME;apply basename_suffix_slot;try assumption;exact (proj2 RANGE).
Qed.
Lemma basename_trim_above:forall s0 m n r off,path_pre s0 ->cdecl_arg s0<>0 ->basename_trim s0 m n r ->off<=12 ->
 getmem 32 LittleE 4 m (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 m n r off PRE NZ (FIRST & RANGE & SUFFIX & FRAME & ZERO) OFF;rewrite FRAME by (apply basename_suffix_above;try assumption;exact (proj2 RANGE)).
 apply path_above_read;[apply path_m4_frame|exact OFF].
Qed.
Lemma basename_trim_read:forall s0 m n r j,path_pre s0 ->cdecl_arg s0<>0 ->basename_trim s0 m n r ->j<r ->
 getmem 32 LittleE 1 m (cdecl_arg s0+j)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j).
Proof.
 intros s0 m n r j PRE NZ (FIRST & RANGE & SUFFIX & TRIM) J.
 rewrite (path_trimmed_prefix _ _ _ _ _ j (proj1 FIRST) (proj2 RANGE) J TRIM).
 apply (path_input_reads s0 (basename_seed s0) PRE NZ (path_m4_frame s0 _ _));intros i I;apply (proj1 (proj2 FIRST));clear - I J RANGE;lia.
Qed.
Lemma basename_trim_start:forall s0 n,first_nul (s0 V_MEM32) (cdecl_arg s0) n ->0<n ->basename_trim s0 (basename_seed s0) n n.
Proof.
 intros s0 n FIRST N;split;[exact FIRST|];split;[clear - N;lia|];split;[apply path_slash_suffix_initial|apply path_trimmed_initial].
Qed.
Lemma basename_trim_step:forall s0 m n r,path_pre s0 ->cdecl_arg s0<>0 ->basename_trim s0 m n r ->1<r ->
 getmem 32 LittleE 1 m (cdecl_arg s0+(r-1))=47 ->basename_trim s0 (setmem 32 LittleE 1 m (cdecl_arg s0+(r-1)) 0) n (r-1).
Proof.
 intros s0 m n r PRE NZ OLD R BYTE;rewrite (basename_trim_read s0 m n r (r-1) PRE NZ OLD ltac:(clear - R;lia)) in BYTE.
 destruct OLD as (FIRST & RANGE & SUFFIX & TRIM);split;[exact FIRST|];split;[clear - RANGE R;lia|];split.
 - apply path_slash_suffix_advance;try assumption;clear - R;lia.
 - apply path_trimmed_advance;[exact (proj1 FIRST)|split;[clear - R;lia|exact (proj2 RANGE)]|exact TRIM].
Qed.
Lemma basename_result_ra:forall s0 ret m,path_pre s0 ->basename_result s0 ret m ->
 getmem 32 LittleE 4 m (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
 intros s0 ret m PRE [[INACTIVE [RET ->]]|[NZ (n & r & b & TRIM & STOP & COMPONENT & RET)]].
 - pose proof (path_above_read s0 (path_m2 s0 0x46786) 0 (path_m2_frame s0 _) ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;exact RA.
 - pose proof (basename_trim_above s0 m n r 0 PRE NZ TRIM ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;exact RA.
Qed.
