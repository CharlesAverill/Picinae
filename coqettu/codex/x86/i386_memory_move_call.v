(* Exact argument-swapped bcopy frame and original-source overlap transport. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_unary_call i386_byte_copy i386_copy_call i386_memory i386_memory_copy i386_memory_move i386_reverse_copy.
From Picinae.coqettu.codex.x86 Require Import i386_reverse_sources.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition bcopy_m2 s0:=unary_m2 s0 0x75d48.
Definition bcopy_m3 s0:=setmem 32 LittleE 4 (bcopy_m2 s0) (msub 32 (s0 R_ESP) 20) (memory_copy_count s0).
Definition bcopy_m4 s0:=setmem 32 LittleE 4 (bcopy_m3 s0) (msub 32 (s0 R_ESP) 24) (cdecl_arg s0).
Definition bcopy_m5 s0:=setmem 32 LittleE 4 (bcopy_m4 s0) (msub 32 (s0 R_ESP) 28) (binary_arg2 s0).
Definition bcopy_entry s0:=setmem 32 LittleE 4 (bcopy_m5 s0) (msub 32 (s0 R_ESP) 32) 0x75d62.
Definition bcopy_seed s0:=setmem 32 LittleE 4
 (setmem 32 LittleE 4 (bcopy_entry s0) (msub 32 (s0 R_ESP) 36) (s0 R_ESI))
 (msub 32 (s0 R_ESP) 40) (s0 R_EDI).
Definition bcopy_forward s0:=memory_copy_count s0<=?msub 32(binary_arg2 s0)(cdecl_arg s0).
Definition bcopy_endmem s0:=if bcopy_forward s0
 then copy_bytes(s0 V_MEM32)(cdecl_arg s0)(binary_arg2 s0)(memory_copy_count s0)(bcopy_seed s0)
 else reverse_copy_bytes(s0 V_MEM32)(cdecl_arg s0)(binary_arg2 s0)(memory_copy_count s0)(memory_copy_count s0)(bcopy_seed s0).
Definition bcopy_reference s0:=s0[V_MEM32:=bcopy_endmem s0].
Definition bcopy_pre s0:=models x86typctx s0 /\s0 R_DF=0 /\
 ~overlap 32(msub 32(s0 R_ESP)40)44(binary_arg2 s0)(memory_copy_count s0) /\
 ~overlap 32(msub 32(s0 R_ESP)40)40(cdecl_arg s0)(memory_copy_count s0) /\
 (msub 32(binary_arg2 s0)(cdecl_arg s0)<memory_copy_count s0 ->
  binary_arg2 s0+memory_copy_count s0<=2^32 /\cdecl_arg s0+memory_copy_count s0<=2^32).
Definition bcopy_frame s0 m depth s:=unary_frame s0 m depth s /\s R_DF=0.
Lemma bcopy_m2_outer:forall s0 off,off<=12 ->getmem 32 LittleE 4 (bcopy_m2 s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros s0 off OFF;unfold bcopy_m2,unary_m2,unary_m1,save_ebx_memory.
 rewrite (N.add_comm off),!deep_stack_word_frame by (clear - OFF;lia);reflexivity.
Qed.
Lemma bcopy_callee_args:forall s0 sc,bcopy_frame s0 (bcopy_entry s0) 32 sc ->
 cdecl_arg sc=binary_arg2 s0 /\binary_arg2 sc=cdecl_arg s0 /\memory_copy_count sc=memory_copy_count s0.
Proof.
 intros s0 sc [(MEM & SP & SI & DI & BP & RD & WR) DF].
 change(getmem 32 LittleE 4(sc V_MEM32)(4+sc R_ESP)=binary_arg2 s0 /\getmem 32 LittleE 4(sc V_MEM32)(8+sc R_ESP)=cdecl_arg s0 /\getmem 32 LittleE 4(sc V_MEM32)(12+sc R_ESP)=memory_copy_count s0).
 rewrite MEM,SP;psimpl.
 unfold bcopy_entry,bcopy_m5,bcopy_m4,bcopy_m3.
 repeat split;rewrite !deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia);apply N.mod_small;
 first[unfold cdecl_arg;apply getmem_bound|unfold binary_arg2;apply getmem_bound|apply memory_copy_count_bound].
Qed.
Lemma bcopy_entry_read:forall s0 i,bcopy_pre s0 ->i<memory_copy_count s0 ->
 getmem 32 LittleE 1 (bcopy_entry s0) (cdecl_arg s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+i).
Proof.
 intros s0 i (_ & DF & DEST & STACK & NO) I.
 unfold bcopy_entry,bcopy_m5,bcopy_m4,bcopy_m3,bcopy_m2,unary_m2,unary_m1,save_ebx_memory.
 rewrite !descending_stack_read with (total:=40) (n:=memory_copy_count s0) (off:=i) by (first[exact STACK|clear - I;lia]);reflexivity.
Qed.
Lemma bcopy_callee_pre:forall s0 sc,bcopy_pre s0 ->models x86typctx sc ->bcopy_frame s0(bcopy_entry s0)32 sc ->memory_move_pre sc.
Proof.
 intros s0 sc PRE MDL F;pose proof(bcopy_callee_args s0 sc F)as(P & Q & N).
 destruct PRE as(M & DF & DEST & STACK & BOUNDS);destruct F as[(MEM & SP & SI & DI & BP & RD & WR)CDF].
 unfold memory_move_pre,memory_move_reverse;rewrite P,Q,N,SP;psimpl;split;[exact MDL|];split;[exact CDF|];split;[|split;[|exact BOUNDS]].
 - eapply noverlap_shrink;[|exact DEST];rewrite msub_diag;clear;lia.
 - eapply noverlap_shrink;[|exact STACK];rewrite msub_diag;clear;lia.
Qed.
Lemma bcopy_callee_endmem:forall s0 sc,bcopy_pre s0 ->bcopy_frame s0(bcopy_entry s0)32 sc ->
 memory_move_memory sc=bcopy_endmem s0.
Proof.
 intros s0 sc PRE F;pose proof(bcopy_callee_args s0 sc F)as(P & Q & N).
 destruct F as[(MEM & SP & SI & DI & BP & RD & WR)DF].
 unfold memory_move_memory;rewrite P,Q,N;unfold bcopy_endmem,bcopy_forward.
 destruct(memory_copy_count s0<=?msub 32(binary_arg2 s0)(cdecl_arg s0)).
 - unfold memory_copy_memory,save_si_di_memory;rewrite MEM,P,Q,SP,SI,DI;psimpl;rewrite <-!msub_add_distr.
   change(copy_bytes(bcopy_entry s0)(cdecl_arg s0)(binary_arg2 s0)(memory_copy_count s0)(bcopy_seed s0)=copy_bytes(s0 V_MEM32)(cdecl_arg s0)(binary_arg2 s0)(memory_copy_count s0)(bcopy_seed s0)).
   apply copy_bytes_sources;intros i I;apply bcopy_entry_read;assumption.
 - unfold memory_move_reverse_memory,save_si_di_memory;rewrite MEM,P,Q,N,SP,SI,DI;psimpl;rewrite <-!msub_add_distr.
   change(reverse_copy_bytes(bcopy_entry s0)(cdecl_arg s0)(binary_arg2 s0)(memory_copy_count s0)(memory_copy_count s0)(bcopy_seed s0)=reverse_copy_bytes(s0 V_MEM32)(cdecl_arg s0)(binary_arg2 s0)(memory_copy_count s0)(memory_copy_count s0)(bcopy_seed s0)).
   apply reverse_copy_sources;[apply N.le_refl|];intros i I;apply bcopy_entry_read;assumption.
Qed.
Lemma bcopy_seed_outer:forall s0 off,off<=12 ->getmem 32 LittleE 4(bcopy_seed s0)(off+s0 R_ESP)=getmem 32 LittleE 4(s0 V_MEM32)(off+s0 R_ESP).
Proof.
 intros s0 off OFF;unfold bcopy_seed,bcopy_entry,bcopy_m5,bcopy_m4,bcopy_m3.
 rewrite(N.add_comm off),!deep_stack_word_frame by(clear - OFF;lia).
 rewrite(N.add_comm(s0 R_ESP));apply bcopy_m2_outer;exact OFF.
Qed.
Lemma bcopy_endmem_frame:forall s0,memory_region_frame(bcopy_seed s0)(bcopy_endmem s0)(binary_arg2 s0)(memory_copy_count s0).
Proof.
 intro s0;unfold bcopy_endmem;destruct(bcopy_forward s0).
 - apply copy_bytes_frame.
 - intros a count NO;pose proof(reverse_copy_tail_frame(s0 V_MEM32)(cdecl_arg s0)(binary_arg2 s0)(memory_copy_count s0)(memory_copy_count s0)(bcopy_seed s0)(N.le_refl _)a count)as FR.
   rewrite N.sub_diag,N.add_0_r in FR;exact(FR NO).
Qed.
Lemma bcopy_endmem_ra:forall s0,bcopy_pre s0 ->getmem 32 LittleE 4(bcopy_endmem s0)(s0 R_ESP)=getmem 32 LittleE 4(s0 V_MEM32)(s0 R_ESP).
Proof.
 intros s0(_ & DF & DEST & _);rewrite bcopy_endmem_frame.
 - pose proof(bcopy_seed_outer s0 0 ltac:(clear;lia))as RA;rewrite N.add_0_l in RA;exact RA.
 - apply noverlap_symmetry;eapply noverlap_shrink;[|exact DEST].
   rewrite msub_msub_distr,msub_diag;change(44<=44);apply N.le_refl.
Qed.
Lemma bcopy_endmem_bx:forall s0,bcopy_pre s0 ->getmem 32 LittleE 4(bcopy_endmem s0)(msub 32(s0 R_ESP)4)=s0 R_EBX.
Proof.
 intros s0 PRE;rewrite bcopy_endmem_frame.
 - unfold bcopy_seed,bcopy_entry,bcopy_m5,bcopy_m4,bcopy_m3,bcopy_m2,unary_m2,unary_m1.
   rewrite !deep_saved_word_frame by(clear;lia);apply saved_ebx_load;exact(proj1 PRE R_EBX 32 eq_refl).
 - apply noverlap_symmetry;eapply noverlap_shrink;[|exact(proj1(proj2(proj2 PRE)))].
   rewrite stack_depth_difference,msub_sub by(clear;lia);rewrite N.mod_small by(clear;lia);clear;lia.
Qed.
Definition bcopy_contents s0 m:=forall i,i<memory_copy_count s0 ->
 getmem 32 LittleE 1 m(binary_arg2 s0+i)=getmem 32 LittleE 1(s0 V_MEM32)(cdecl_arg s0+i).
Lemma bcopy_contents_result:forall s0,bcopy_contents s0(bcopy_endmem s0).
Proof.
 intro s0;unfold bcopy_contents,bcopy_endmem;destruct(bcopy_forward s0);intros i I.
 - apply copy_bytes_prefix;[pose proof(memory_copy_count_bound s0);lia|exact I].
 - apply reverse_copy_result;[pose proof(memory_copy_count_bound s0);lia|exact I].
Qed.
