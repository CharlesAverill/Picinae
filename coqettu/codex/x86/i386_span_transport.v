(* Pure original-memory prefix, membership and first-span-stop transport. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_strings i386_string_span i386_memory i386_span_stack i386_span_outer i386_stack4.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition span_prefix_reads (m0 m:memory) p:=forall k,nonzero_prefix m0 p k ->getmem 32 LittleE 1 m (p+k)=getmem 32 LittleE 1 m0 (p+k).
Lemma span_prefix_transport_back:forall m0 m p k,span_prefix_reads m0 m p ->nonzero_prefix m p k ->nonzero_prefix m0 p k.
Proof.
 intros m0 m p k READ PREFIX;unfold nonzero_prefix in *;eapply conditional_prefix_transfer;[|exact PREFIX];intros j J;apply READ;exact J.
Qed.
Lemma span_prefix_transport_forward:forall m0 m p k,span_prefix_reads m0 m p ->nonzero_prefix m0 p k ->nonzero_prefix m p k.
Proof.
 intros m0 m p k READ PREFIX i I;rewrite READ;[apply PREFIX;exact I|intros j J;apply PREFIX;clear - I J;lia].
Qed.
Lemma span_reject_transport:forall m0 m q,span_prefix_reads m0 m q ->forall c,reject_member m q c <->reject_member m0 q c.
Proof.
 intros m0 m q READ c;split;intros (i & P & E & NZ);exists i.
 - pose proof (span_prefix_transport_back m0 m q i READ P) as ORIG;split;[exact ORIG|];split;[rewrite READ in E;assumption|exact NZ].
 - split;[apply (span_prefix_transport_forward m0 m q i READ P)|];split;[rewrite READ;assumption|exact NZ].
Qed.
Lemma span_stop_transport:forall m0 m p q k,span_prefix_reads m0 m p ->span_prefix_reads m0 m q ->
 string_span_stop m p q k ->string_span_stop m0 p q k.
Proof.
 intros m0 m p q k INPUT REJECT [PREFIX STOP].
 pose proof (span_prefix_transport_back m0 m p k INPUT (string_span_prefix_nonzero _ _ _ _ PREFIX)) as ORIG.
 assert (READ:forall j,j<=k ->getmem 32 LittleE 1 m (p+j)=getmem 32 LittleE 1 m0 (p+j)).
 { intros j J;apply INPUT;intros i I;apply ORIG;clear - I J;lia. }
 split.
 - intros i I;destruct (PREFIX i I) as [NZ NO];rewrite READ in NZ,NO by (clear - I;lia);split;[exact NZ|];intro MEMBER;apply NO;apply (proj2 (span_reject_transport m0 m q REJECT _));exact MEMBER.
 - rewrite READ in STOP by (clear;lia);destruct STOP as [ZERO|MEMBER];[left;exact ZERO|right;apply (proj1 (span_reject_transport m0 m q REJECT _));exact MEMBER].
Qed.
Lemma span_outer_compose_frame:forall s0 sc m,sc R_ESP=msub 32 (s0 R_ESP) 32 ->span_outer_memory_frame s0 (sc V_MEM32) ->span_memory_frame sc m ->span_outer_memory_frame s0 m.
Proof.
 intros s0 sc m SP SEED FRAME a n NO;unfold span_memory_frame,span_window in FRAME;rewrite SP in FRAME;psimpl in FRAME.
 rewrite (FRAME a n);[apply SEED;exact NO|apply (descending_stack_subregion (s0 R_ESP) 144 144 112 a n);try (clear;lia);exact NO].
Qed.
