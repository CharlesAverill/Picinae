(* Preparatory memory lemmas only: no lsearch function contract is claimed. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_memory i386_byte_fill i386_deep_stack.
From Picinae.coqettu.codex.x86 Require Import i386_array_search i386_linear_search.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition linear_count_pointer s0:=getmem 32 LittleE 4 (s0 V_MEM32) (12+s0 R_ESP).
Definition linear_count s0:=getmem 32 LittleE 4 (s0 V_MEM32) (linear_count_pointer s0).
Definition linear_width s0:=getmem 32 LittleE 4 (s0 V_MEM32) (16+s0 R_ESP).
Definition linear_comparator s0:=getmem 32 LittleE 4 (s0 V_MEM32) (20+s0 R_ESP).
Definition linear_element s0 i:=array_element (binary_arg2 s0) (linear_width s0) i.
Definition linear_original_data s0 m:=
 (forall j,j<linear_width s0 ->getmem 32 LittleE 1 m (cdecl_arg s0+j)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j)) /\
 (forall i j,i<linear_count s0 ->j<linear_width s0 ->getmem 32 LittleE 1 m (linear_element s0 i+j)=getmem 32 LittleE 1 (s0 V_MEM32) (linear_element s0 i+j)).
Definition linear_count_data_disjoint s0:=
 (forall j,j<linear_width s0 ->~overlap 32 (linear_count_pointer s0) 4 (cdecl_arg s0+j) 1) /\
 (forall i j,i<linear_count s0 ->j<linear_width s0 ->~overlap 32 (linear_count_pointer s0) 4 (linear_element s0 i+j) 1).
Definition lsearch_window s0:=msub 32 (s0 R_ESP) 72.
Definition lsearch_memory_frame s0 m:=memory_region_frame (s0 V_MEM32) m (lsearch_window s0) 96.
Definition linear_increment_memory s0 m:=setmem 32 LittleE 4 m (linear_count_pointer s0) (linear_count s0+1).
Lemma linear_count_bound:forall s0,linear_count s0<2^32.
Proof. intro;unfold linear_count;apply getmem_bound. Qed.
Lemma linear_increment_word:forall s0 m,getmem 32 LittleE 4 (linear_increment_memory s0 m) (linear_count_pointer s0)=(linear_count s0+1) mod 2^32.
Proof. intros;unfold linear_increment_memory;rewrite getmem_setmem by (clear;lia);reflexivity. Qed.
Lemma linear_increment_preserves_data:forall s0 m,linear_count_data_disjoint s0 ->linear_original_data s0 m ->linear_original_data s0 (linear_increment_memory s0 m).
Proof.
 intros s0 m [KS AS] [KD AD];unfold linear_increment_memory;split.
 - intros j J;rewrite getmem_noverlap by (apply noverlap_symmetry;apply KS;exact J);apply KD;exact J.
 - intros i j I J;rewrite getmem_noverlap by (apply noverlap_symmetry;apply AS;assumption);apply AD;assumption.
Qed.
Lemma lsearch_stack_store_frame:forall s0 m d value,4<=d ->d<=72 ->lsearch_memory_frame s0 m ->
 lsearch_memory_frame s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) d) value).
Proof.
 intros s0 m d value LO HI FRAME;unfold lsearch_memory_frame in *.
 assert (ADDR:msub 32 (s0 R_ESP) d=(lsearch_window s0+(72-d)) mod 2^32).
 { unfold lsearch_window;replace 72 with (d+(72-d)) at 1 by (clear - HI;lia);rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt;reflexivity. }
 rewrite ADDR,setmem_mod_l;apply byte_fill_frame_store;[clear - LO HI;lia|exact FRAME].
Qed.
