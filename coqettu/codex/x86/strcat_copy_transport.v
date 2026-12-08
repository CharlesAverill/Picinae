(* Translate checked strcpy's exact stack/copy snapshot to original append. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_strings i386_memory i386_byte_copy i386_copy_call i386_string_copy i386_span_transport.
From Picinae.coqettu.codex.x86 Require Import i386_append_memory strcat_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strcat_copy_original_first:forall s0 d sc k,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 strcat_frame s0 (strcat_copy_m3 s0 d) 32 sc ->first_nul (sc V_MEM32) (binary_arg2 sc) k ->
 first_nul (s0 V_MEM32) (binary_arg2 s0) k.
Proof.
 intros s0 d sc k PRE FIRST F (BOUND & PREFIX & ZERO);pose proof (strcat_copy_args s0 d sc F) as [P Q].
 rewrite Q,(proj1 F) in PREFIX,ZERO.
 pose proof (append_source_reads s0 d (strcat_copy_m3 s0 d) PRE FIRST (strcat_copy_frame s0 d)) as READ.
 pose proof (span_prefix_transport_back _ _ _ k READ PREFIX) as ORIG.
 split;[exact BOUND|];split;[exact ORIG|];rewrite (READ k ORIG) in ZERO;exact ZERO.
Qed.
Lemma strcat_nested_seed:forall s0 d sc,strcat_frame s0 (strcat_copy_m3 s0 d) 32 sc ->strcpy_seed sc=strcat_copy_seed s0 d.
Proof.
 intros s0 d sc F;pose proof (strcat_copy_args s0 d sc F) as [P Q].
 destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF).
 unfold strcpy_seed,strcpy_entry,strcpy_m2,strcpy_m1;rewrite MEM,SP,SI,BX,P,Q;psimpl.
 unfold strcat_copy_seed;reflexivity.
Qed.
Lemma append_copy_dest_mod:forall source q p k m,
 copy_bytes source q (p mod 2^32) k m=copy_bytes source q p k m.
Proof.
 intros source q p k;induction k using N.peano_ind;intro m;[reflexivity|].
 replace (N.succ k) with (k+1) by (clear;lia);rewrite !copy_bytes_succ,IHk.
 rewrite <-setmem_mod_l at 1;rewrite mp2_add_l,setmem_mod_l;reflexivity.
Qed.
Lemma strcat_copy_endmem:forall s0 d sc k,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 strcat_frame s0 (strcat_copy_m3 s0 d) 32 sc ->nonzero_prefix (sc V_MEM32) (binary_arg2 sc) k ->
 strcpy_endmem sc k=strcat_endmem s0 d k.
Proof.
 intros s0 d sc k PRE FIRST F PREFIX;pose proof (strcat_copy_args s0 d sc F) as [P Q].
 rewrite Q,(proj1 F) in PREFIX.
 pose proof (append_source_reads s0 d (strcat_copy_m3 s0 d) PRE FIRST (strcat_copy_frame s0 d)) as READ.
 pose proof (span_prefix_transport_back _ _ _ k READ PREFIX) as ORIG.
 unfold strcpy_endmem,strcat_endmem,append_endmem,copy_terminated;rewrite (strcat_nested_seed s0 d sc F),P,Q.
 unfold strcat_tail;rewrite <-setmem_mod_l at 1;rewrite mp2_add_l,setmem_mod_l.
 apply f_equal with (f:=fun m=>setmem 32 LittleE 1 m (cdecl_arg s0+d+k) 0).
 rewrite append_copy_dest_mod.
 apply copy_bytes_sources;intros i I;rewrite (proj1 F);apply READ;intros j J;apply ORIG;clear - I J;lia.
Qed.
Lemma strcat_endmem_saved:forall s0 d k,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->append_saved s0 (strcat_endmem s0 d k).
Proof. intros;apply append_endmem_saved;try assumption;apply strcat_seed_saved;exact (proj1 H). Qed.
Lemma strcat_endmem_above:forall s0 d k off,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->off<=12 ->
 getmem 32 LittleE 4 (strcat_endmem s0 d k) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
 intros;unfold strcat_endmem;rewrite append_endmem_above by assumption;apply append_above_read;[apply strcat_seed_frame|exact H2].
Qed.
Lemma strcat_contents:forall s0 d k,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->append_contents s0 d k (strcat_endmem s0 d k).
Proof. intros;apply append_endmem_contents;try assumption;apply strcat_seed_frame. Qed.
