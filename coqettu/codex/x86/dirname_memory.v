(* Original dirname outcomes, one separator store and protected ABI reads. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_strings i386_stack i386_binary_call i386_byte_copy.
From Picinae.coqettu.codex.x86 Require Import i386_pathname i386_path_stack i386_directory_span.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition dirname_seed s0:=path_m4 s0 0x46806 0x46834.
Definition dirname_shape s0 n r:=first_nul (s0 V_MEM32) (cdecl_arg s0) n /\1<=r<=n /\path_slash_suffix (s0 V_MEM32) (cdecl_arg s0) n r.
Definition dirname_cut s0 d:=setmem 32 LittleE 1 (dirname_seed s0) (cdecl_arg s0+d) 0.
Definition dirname_result s0 ret m:=
 ((cdecl_arg s0=0 \/getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0)=0) /\ret=path_dot /\m=path_m2 s0 0x46806) \/
 (cdecl_arg s0<>0 /\exists n r,dirname_shape s0 n r /\directory_component (s0 V_MEM32) (cdecl_arg s0) r 0 /\ret=path_dot /\m=dirname_seed s0) \/
 (cdecl_arg s0<>0 /\exists n,first_nul (s0 V_MEM32) (cdecl_arg s0) n /\0<n /\
  (forall j,j<n ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j)=47) /\ret=path_slash /\m=dirname_seed s0) \/
 (cdecl_arg s0<>0 /\exists n r sep,dirname_shape s0 n r /\directory_separator (s0 V_MEM32) (cdecl_arg s0) r sep /\
  (forall j,j<=sep ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j)=47) /\ret=path_slash /\m=dirname_seed s0) \/
 (cdecl_arg s0<>0 /\exists n r sep d,dirname_shape s0 n r /\directory_separator (s0 V_MEM32) (cdecl_arg s0) r sep /\
  0<d<=sep /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(d-1))<>47 /\
  (forall j,d<=j<=sep ->getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j)=47) /\ret=cdecl_arg s0 /\m=dirname_cut s0 d).
Lemma dirname_seed_read:forall s0 n j,path_pre s0 ->cdecl_arg s0<>0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) n ->j<=n ->
 getmem 32 LittleE 1 (dirname_seed s0) (cdecl_arg s0+j)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j).
Proof.
 intros s0 n j PRE NZ FIRST J;apply (path_input_reads s0 (dirname_seed s0) PRE NZ (path_m4_frame s0 _ _));intros i I;apply (proj1 (proj2 FIRST));clear - I J;lia.
Qed.
Lemma dirname_cut_slot:forall s0 n d depth,path_pre s0 ->cdecl_arg s0<>0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) n ->d<n ->depth<=32 ->
 getmem 32 LittleE 4 (dirname_cut s0 d) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (dirname_seed s0) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 n d depth PRE NZ FIRST D DEP;unfold dirname_cut;apply getmem_noverlap.
 assert (PREFIX:nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) d) by (intros i I;apply (proj1 (proj2 FIRST));clear - I D;lia).
 pose proof (path_protected_slot s0 _ _ depth ((proj2 PRE) NZ d PREFIX) DEP) as NO.
 apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;exact NO];rewrite msub_diag;clear;lia.
Qed.
Lemma dirname_cut_above:forall s0 n d off,path_pre s0 ->cdecl_arg s0<>0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) n ->d<n ->off<=12 ->
 getmem 32 LittleE 4 (dirname_cut s0 d) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 n d off PRE NZ FIRST D OFF;unfold dirname_cut;rewrite getmem_noverlap.
 - apply path_above_read;[apply path_m4_frame|exact OFF].
 - assert (PREFIX:nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) d) by (intros i I;apply (proj1 (proj2 FIRST));clear - I D;lia).
   pose proof (path_protected_above s0 _ _ off ((proj2 PRE) NZ d PREFIX) OFF) as NO.
   apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;exact NO];rewrite msub_diag;clear;lia.
Qed.
Lemma dirname_cut_first_nul:forall s0 n d,path_pre s0 ->cdecl_arg s0<>0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) n ->d<n ->
 first_nul (dirname_cut s0 d) (cdecl_arg s0) d.
Proof.
 intros s0 n d PRE NZ FIRST D;split;[pose proof (proj1 FIRST) as BOUND;clear - D BOUND;lia|];split.
 - intros i I;unfold dirname_cut;rewrite getmem_noverlap.
   + rewrite (dirname_seed_read s0 n i PRE NZ FIRST ltac:(clear - I D;lia));apply (proj1 (proj2 FIRST));clear - I D;lia.
   + apply distinct_byte_cells with (n:=n);pose proof (proj1 FIRST) as BOUND;clear - D I BOUND;lia.
 - unfold dirname_cut;rewrite getmem_setmem by (clear;lia);reflexivity.
Qed.
