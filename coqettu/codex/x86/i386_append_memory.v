(* Original string append: enclosing nested-call frame and frozen-source copy. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_binary_call i386_strings i386_memory i386_byte_copy i386_byte_fill i386_span_transport i386_span_outer.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition append_window s0:=msub 32 (s0 R_ESP) 72.
Definition append_frame s0 m:=memory_region_frame (s0 V_MEM32) m (append_window s0) 72.
Definition append_avoids s0 p n:=~overlap 32 (append_window s0) 72 p n.
Definition append_protected s0 p n:=~overlap 32 (append_window s0) 88 p n.
Definition append_saved s0 m:=getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_ESI /\getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 8)=s0 R_EBX.
Definition append_pre s0:=models x86typctx s0 /\
 (forall d,nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) d ->append_avoids s0 (cdecl_arg s0+d) 4) /\
 forall d k,first_nul (s0 V_MEM32) (cdecl_arg s0) d ->nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->
 append_protected s0 (cdecl_arg s0) (d+k+1) /\append_avoids s0 (binary_arg2 s0+k) 4 /\
 ~overlap 32 (cdecl_arg s0+d) k (binary_arg2 s0+k) 4.
Definition append_endmem s0 d k seed:=copy_terminated (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0+d) k seed.
Definition append_contents s0 d k m:=
 (forall i,i<d ->getmem 32 LittleE 1 m (cdecl_arg s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+i)) /\
 (forall i,i<k ->getmem 32 LittleE 1 m (cdecl_arg s0+d+i)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+i)) /\
 getmem 32 LittleE 1 m (cdecl_arg s0+d+k)=0.
Lemma append_store_frame:forall s0 m depth value,4<=depth ->depth<=72 ->append_frame s0 m ->
 append_frame s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth) value).
Proof.
 intros s0 m depth value LO HI OLD;unfold append_frame in *.
 assert (ADDR:msub 32 (s0 R_ESP) depth=(append_window s0+(72-depth)) mod 2^32).
 { unfold append_window;replace 72 with (depth+(72-depth)) at 1 by (clear - HI;lia).
   rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt;reflexivity. }
 rewrite ADDR,setmem_mod_l;apply byte_fill_frame_store;[clear - LO HI;lia|exact OLD].
Qed.
Lemma append_above_read:forall s0 m off,append_frame s0 m ->off<=12 ->
 getmem 32 LittleE 4 m (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof. intros;apply H;apply span_outer_above_avoids;clear - H0;lia. Qed.
Lemma append_protected_slot:forall s0 p n d,append_protected s0 p n ->d<=72 ->
 ~overlap 32 (msub 32 (s0 R_ESP) d) 4 p n.
Proof.
 intros s0 p n d NO D;eapply noverlap_shrink;[|exact NO];unfold append_window;rewrite stack_depth_difference,msub_sub by exact D.
 rewrite N.mod_small by (clear - D;lia);clear - D;lia.
Qed.
Lemma append_dest_reads:forall s0 m,append_pre s0 ->append_frame s0 m ->span_prefix_reads (s0 V_MEM32) m (cdecl_arg s0).
Proof.
 intros s0 m PRE FRAME d PREFIX;apply FRAME.
 pose proof ((proj1 (proj2 PRE)) d PREFIX) as NO;apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;exact NO];rewrite msub_diag;clear;lia.
Qed.
Lemma append_dest_first:forall s0 m d,append_pre s0 ->append_frame s0 m ->
 first_nul m (cdecl_arg s0) d ->first_nul (s0 V_MEM32) (cdecl_arg s0) d.
Proof.
 intros s0 m d PRE FRAME [BOUND [PREFIX ZERO]];pose proof (append_dest_reads s0 m PRE FRAME) as READ.
 pose proof (span_prefix_transport_back _ _ _ d READ PREFIX) as ORIG.
 split;[exact BOUND|];split;[exact ORIG|];rewrite (READ d ORIG) in ZERO;exact ZERO.
Qed.
Lemma append_source_reads:forall s0 d m,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->append_frame s0 m ->
 span_prefix_reads (s0 V_MEM32) m (binary_arg2 s0).
Proof.
 intros s0 d m PRE FIRST FRAME k PREFIX;apply FRAME.
 pose proof (proj1 (proj2 ((proj2 (proj2 PRE)) d k FIRST PREFIX))) as NO.
 apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;exact NO];rewrite msub_diag;clear;lia.
Qed.
Lemma append_copy_bound:forall s0 d k,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->d+k+1<2^32.
Proof.
 intros s0 d k PRE FIRST PREFIX;pose proof (proj1 ((proj2 (proj2 PRE)) d k FIRST PREFIX)) as NO.
 destruct (noverlap_sep 32 _ _ _ _ NO) as [LE|ZERO];[|discriminate].
 pose proof (msub_lt 32 (append_window s0) (cdecl_arg s0)) as BOUND;clear - LE BOUND;lia.
Qed.
Lemma append_endmem_slot:forall s0 d k seed depth,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->depth<=72 ->
 getmem 32 LittleE 4 (append_endmem s0 d k seed) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 seed (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 d k seed depth PRE FIRST PREFIX D;unfold append_endmem;apply copy_terminated_frame;apply noverlap_symmetry.
 pose proof (append_protected_slot s0 (cdecl_arg s0) (d+k+1) depth (proj1 ((proj2 (proj2 PRE)) d k FIRST PREFIX)) D) as NO.
 apply (noverlap_index_r 32 _ _ _ _ d (k+1) NO);clear;lia.
Qed.
Lemma append_endmem_above:forall s0 d k seed off,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->off<=12 ->
 getmem 32 LittleE 4 (append_endmem s0 d k seed) (off+s0 R_ESP)=getmem 32 LittleE 4 seed (off+s0 R_ESP).
Proof.
 intros s0 d k seed off PRE FIRST PREFIX OFF;unfold append_endmem;apply copy_terminated_frame;apply noverlap_symmetry.
 assert (SLOT:~overlap 32 (off+s0 R_ESP) 4 (cdecl_arg s0) (d+k+1)).
 { eapply noverlap_shrink;[|exact (proj1 ((proj2 (proj2 PRE)) d k FIRST PREFIX))].
   unfold append_window;rewrite (N.add_comm off (s0 R_ESP)),msub_msub_distr,add_msub_l,mp2_add_l.
   rewrite N.mod_small by (clear - OFF;lia);clear - OFF;lia. }
 apply (noverlap_index_r 32 _ _ _ _ d (k+1) SLOT);clear;lia.
Qed.
Lemma append_endmem_saved:forall s0 d k seed,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->append_saved s0 seed ->append_saved s0 (append_endmem s0 d k seed).
Proof. intros;unfold append_saved in *;rewrite !append_endmem_slot by (try assumption;clear;lia);exact H2. Qed.
Lemma append_endmem_contents:forall s0 d k seed,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k ->append_frame s0 seed ->append_contents s0 d k (append_endmem s0 d k seed).
Proof.
 intros s0 d k seed PRE FIRST PREFIX FRAME;pose proof (append_copy_bound s0 d k PRE FIRST PREFIX) as BOUND.
 unfold append_contents,append_endmem;split.
 - intros i I;rewrite copy_terminated_frame.
   + apply (append_dest_reads s0 seed PRE FRAME);intros j J;apply (proj1 (proj2 FIRST));clear - J I;lia.
   + intros (u & v & U & V & EQ).
     replace (cdecl_arg s0+d+u) with (cdecl_arg s0+(d+u)) in EQ by (clear;lia).
     replace (cdecl_arg s0+i+v) with (cdecl_arg s0+(i+v)) in EQ by (clear;lia).
     apply (f_equal (fun a=>msub 32 a (cdecl_arg s0))) in EQ;cbn beta in EQ.
     rewrite !msub_mod_l,!add_msub_l in EQ by reflexivity;rewrite !N.mod_small in EQ by (clear - BOUND I U V;lia);clear - EQ I U V;lia.
 - split;[intros i I;apply copy_terminated_prefix;clear - BOUND I;lia|apply copy_terminated_zero].
Qed.
