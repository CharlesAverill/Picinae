(* Enclosing frame and original-memory transport for calls to strcspn. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_stack4 i386_unary_call i386_binary_call i386_memory i386_byte_fill i386_strings i386_string_span i386_span_stack.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition span_outer_window s0:=msub 32 (s0 R_ESP) 144.
Definition span_outer_memory_frame s0 m:=memory_region_frame (s0 V_MEM32) m (span_outer_window s0) 144.
Definition span_outer_avoids s0 p width:=~overlap 32 (span_outer_window s0) 144 p width.
Definition span_outer_pre s0:=models x86typctx s0 /\s0 R_DF=0 /\
 (forall k,nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k ->span_outer_avoids s0 (cdecl_arg s0+k) 4) /\
 (forall r,nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r ->span_outer_avoids s0 (binary_arg2 s0+r) 1).
Lemma span_outer_store_frame:forall s0 m depth value,4<=depth ->depth<=144 ->span_outer_memory_frame s0 m ->
 span_outer_memory_frame s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth) value).
Proof.
 intros s0 m depth value LO HI OLD;unfold span_outer_memory_frame in *.
 assert (ADDR:msub 32 (s0 R_ESP) depth=(span_outer_window s0+(144-depth)) mod 2^32).
 { unfold span_outer_window;replace 144 with (depth+(144-depth)) at 1 by (clear - HI;lia).
   rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt;reflexivity. }
 rewrite ADDR,setmem_mod_l;apply byte_fill_frame_store;[clear - LO HI;lia|exact OLD].
Qed.
Lemma span_outer_entry_frame:forall s0 tr cr,span_outer_memory_frame s0 (binary_entry_memory s0 tr cr).
Proof.
 intros;unfold binary_entry_memory,binary_m4,binary_m3,unary_m2,unary_m1,save_ebx_memory.
 repeat (apply span_outer_store_frame;[clear;lia|clear;lia|]);intros a n NO;reflexivity.
Qed.
Lemma span_outer_above_avoids:forall sp depth off,4<=depth ->depth<=144 ->off<=128 ->
 ~overlap 32 (msub 32 sp depth) depth (off+sp) 4.
Proof.
 intros sp depth off LO DEP OFF;apply sep_noverlap.
 - left;rewrite (N.add_comm off sp),msub_msub_distr,add_msub_l,mp2_add_l;rewrite N.mod_small by (clear - LO DEP OFF;lia);clear - LO DEP OFF;lia.
 - left;rewrite <-msub_add_distr;replace (depth+(off+sp)) with (sp+(depth+off)) by (clear;lia).
   rewrite msub_add_distr,msub_diag,msub_0_l;rewrite (N.mod_small (depth+off) (2^32)) by (clear - LO DEP OFF;lia).
   rewrite N.mod_small by (clear - LO DEP OFF;lia);clear - LO DEP OFF;lia.
Qed.
Lemma span_outer_above_read:forall s0 m off,span_outer_memory_frame s0 m ->off<=12 ->
 getmem 32 LittleE 4 m (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof. intros s0 m off FRAME OFF;apply FRAME;apply span_outer_above_avoids;clear - OFF;lia. Qed.
Lemma span_outer_input_byte_avoids:forall s0 k,span_outer_pre s0 ->nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k ->span_outer_avoids s0 (cdecl_arg s0+k) 1.
Proof.
 intros s0 k (_ & DF & SAFE & _) PREFIX;apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;apply SAFE;exact PREFIX];rewrite msub_diag;clear;lia.
Qed.
Lemma span_outer_prefix_back:forall s0 m p k,
 (forall j,nonzero_prefix (s0 V_MEM32) p j ->span_outer_avoids s0 (p+j) 1) ->span_outer_memory_frame s0 m ->
 nonzero_prefix m p k ->nonzero_prefix (s0 V_MEM32) p k.
Proof.
 intros s0 m p k SAFE FRAME PREFIX;unfold nonzero_prefix in *;eapply conditional_prefix_transfer;[|exact PREFIX].
 intros j J;apply FRAME;apply SAFE;exact J.
Qed.
Lemma span_outer_prefix_forward:forall s0 m p k,
 (forall j,nonzero_prefix (s0 V_MEM32) p j ->span_outer_avoids s0 (p+j) 1) ->span_outer_memory_frame s0 m ->
 nonzero_prefix (s0 V_MEM32) p k ->nonzero_prefix m p k.
Proof.
 intros s0 m p k SAFE FRAME PREFIX i I;rewrite FRAME;[apply PREFIX;exact I|].
 apply SAFE;intros j J;apply PREFIX;clear - I J;lia.
Qed.
Lemma span_outer_reject_equiv:forall s0 m,span_outer_pre s0 ->span_outer_memory_frame s0 m ->forall c,
 reject_member m (binary_arg2 s0) c <->reject_member (s0 V_MEM32) (binary_arg2 s0) c.
Proof.
 intros s0 m PRE FRAME c;pose proof PRE as (_ & DF & INPUT & SAFE);split;intros (i & P & E & NZ);exists i.
 - pose proof (span_outer_prefix_back s0 m (binary_arg2 s0) i SAFE FRAME P) as ORIG.
   split;[exact ORIG|];split;[rewrite FRAME in E;[exact E|apply SAFE;exact ORIG]|exact NZ].
 - split;[apply (span_outer_prefix_forward s0 m (binary_arg2 s0) i SAFE FRAME P)|];split;[rewrite FRAME;[exact E|apply SAFE;exact P]|exact NZ].
Qed.
Lemma span_outer_stop_back:forall s0 m k,span_outer_pre s0 ->span_outer_memory_frame s0 m ->
 string_span_stop m (cdecl_arg s0) (binary_arg2 s0) k ->string_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Proof.
 intros s0 m k PRE FRAME [PREFIX STOP].
 assert (SAFE:forall j,nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) j ->span_outer_avoids s0 (cdecl_arg s0+j) 1) by (intros;apply span_outer_input_byte_avoids;assumption).
 pose proof (span_outer_prefix_back s0 m (cdecl_arg s0) k SAFE FRAME (string_span_prefix_nonzero _ _ _ _ PREFIX)) as ORIG.
 assert (READ:forall j,j<=k ->getmem 32 LittleE 1 m (cdecl_arg s0+j)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+j)).
 { intros j J;apply FRAME;apply SAFE;intros i I;apply ORIG;clear - I J;lia. }
 split.
 - intros i I;destruct (PREFIX i I) as [NZ NO];rewrite READ in NZ,NO by (clear - I;lia);split;[exact NZ|].
   intro MEMBER;apply NO;apply (proj2 (span_outer_reject_equiv s0 m PRE FRAME _));exact MEMBER.
 - rewrite READ in STOP by (clear;lia);destruct STOP as [ZERO|MEMBER];[left;exact ZERO|right;apply (proj1 (span_outer_reject_equiv s0 m PRE FRAME _));exact MEMBER].
Qed.
Lemma span_outer_child_frame:forall s0 tr cr sc m,
 unary_frame s0 (binary_entry_memory s0 tr cr) 32 sc ->span_memory_frame sc m ->span_outer_memory_frame s0 m.
Proof.
 intros s0 tr cr sc m F FRAME a n NO;destruct F as (MEM & SP & SI & DI & BP & RD & WR).
 unfold span_memory_frame,span_window in FRAME;rewrite SP in FRAME;psimpl in FRAME.
 rewrite (FRAME a n).
 - rewrite MEM;apply span_outer_entry_frame;exact NO.
 - apply (descending_stack_subregion (s0 R_ESP) 144 144 112 a n);try (clear;lia);exact NO.
Qed.
Lemma span_outer_child_saved:forall s0 tr cr sc m,
 unary_frame s0 (binary_entry_memory s0 tr cr) 32 sc ->span_memory_frame sc m ->s0 R_EBX<2^32 ->
 getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_EBX.
Proof.
 intros s0 tr cr sc m F FRAME BOUND;destruct F as (MEM & SP & SI & DI & BP & RD & WR).
 assert (ADDR:msub 32 (s0 R_ESP) 4=(28+sc R_ESP) mod 2^32) by (rewrite SP;psimpl;reflexivity).
 rewrite ADDR,getmem_mod_l;unfold span_memory_frame,span_window in FRAME.
 rewrite FRAME by (apply span_outer_above_avoids;clear;lia).
 rewrite MEM,SP;psimpl;unfold binary_entry_memory,binary_m4,binary_m3,unary_m2,unary_m1.
 rewrite !deep_saved_word_frame by (clear;lia);apply saved_ebx_load;exact BOUND.
Qed.
