(* Appended bytes equal the original key, including across count-cell updates. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory_copy i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import lsearch_memory lsearch_world lsearch_support lsearch_copy_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_count_key_byte:forall s0 j,lsearch_insert_pre s0 ->j<linear_width s0 ->
 ~overlap 32(linear_count_pointer s0)4(cdecl_arg s0+j)1.
Proof.
 intros s0 j(_ & DEST & DS & CK & DC)J;apply noverlap_symmetry.
 eapply noverlap_shrink with(a1:=cdecl_arg s0)(len1:=linear_width s0).
 - rewrite add_msub_l,N.mod_small by (unfold linear_width in J;pose proof(getmem_bound 32 LittleE 4 (s0 V_MEM32)(16+s0 R_ESP));clear - J H;lia);clear - J;lia.
 - apply noverlap_symmetry;exact CK.
Qed.
Lemma lsearch_copy_key_byte:forall s0 seed sc j,lsearch_pre s0 ->lsearch_insert_pre s0 ->lsearch_world s0 seed ->lsearch_copy_frame s0 seed 64 sc ->j<linear_width s0 ->
 getmem 32 LittleE 1(sc V_MEM32)(cdecl_arg s0+j)=getmem 32 LittleE 1(s0 V_MEM32)(cdecl_arg s0+j).
Proof.
 intros s0 seed sc j PRE INSERT WORLD F J.
 rewrite(proj1 F);unfold lsearch_copy_memory,lsearch_copy_arg3,lsearch_copy_arg2,lsearch_copy_arg1.
 destruct PRE as(MDL & CS & KS & AS).
 rewrite !lsearch_stack_read by(first[apply KS;exact J|clear;lia]).
 unfold linear_increment_memory;rewrite getmem_noverlap.
 - exact(proj1(proj2(proj2(proj2 WORLD))) j J).
 - apply noverlap_symmetry;apply lsearch_count_key_byte;assumption.
Qed.
Lemma lsearch_appended_bytes:forall s0 seed sc,lsearch_pre s0 ->lsearch_insert_pre s0 ->lsearch_world s0 seed ->lsearch_copy_frame s0 seed 64 sc ->forall j,j<linear_width s0 ->
 getmem 32 LittleE 1(memory_copy_memory sc(linear_width s0))(linear_element s0(linear_count s0)+j)=
 getmem 32 LittleE 1(s0 V_MEM32)(cdecl_arg s0+j).
Proof.
 intros s0 seed sc PRE INSERT WORLD F j J.
 pose proof(lsearch_copy_arguments s0 seed sc F)as(DA & SA & COUNT).
 pose proof(memory_copy_contents_result sc)as CONTENTS;unfold memory_copy_contents in CONTENTS;rewrite COUNT,DA,SA in CONTENTS.
 rewrite(CONTENTS j J);apply(lsearch_copy_key_byte s0 seed sc j PRE INSERT WORLD F J).
Qed.
