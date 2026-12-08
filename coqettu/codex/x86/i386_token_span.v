(* Original-memory delimiter skipping followed by a nonempty token span.
   strtok(3), Linux man-pages6.9.1,2024-06-16: delimiters may change between
   calls, leading delimiters are skipped, and returned tokens are nonempty.
   The offsets below are derived by the two executed scanners, never caller
   witnesses. Addresses follow the i386 model's modular byte-load semantics. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_string_span i386_span_transport i386_accept_span.
From Stdlib Require Import NArith Lia.
Open Scope N.
Definition token_start p skip:=(p+skip) mod 2^32.
Definition token_span m p q skip count:=
 accept_span_stop m p q skip /\
 getmem 32 LittleE 1 m (p+skip)<>0 /\
 string_span_stop m (token_start p skip) q count.
Lemma token_prefix_concat:forall m p skip count,
 nonzero_prefix m p skip ->nonzero_prefix m (token_start p skip) count ->
 nonzero_prefix m p (skip+count).
Proof.
 intros m p skip count LEFT RIGHT i I;destruct (N.lt_ge_cases i skip) as [LT|GE].
 - apply LEFT;exact LT.
 - pose proof (RIGHT (i-skip) ltac:(clear - I GE;lia)) as NZ.
   unfold token_start in NZ;rewrite byte_add_mod in NZ.
   replace (skip+(i-skip)) with i in NZ by (clear - GE;lia);exact NZ.
Qed.
Lemma token_suffix_prefix:forall m p skip count,
 nonzero_prefix m p (skip+count) ->nonzero_prefix m (token_start p skip) count.
Proof.
 intros m p skip count PREFIX i I;unfold token_start;rewrite byte_add_mod;apply PREFIX;clear - I;lia.
Qed.
Lemma token_skip_first_nul:forall m p q skip,
 accept_span_stop m p q skip ->getmem 32 LittleE 1 m (p+skip)=0 ->first_nul m p skip.
Proof.
 intros m p q skip STOP ZERO;split;[apply (accept_span_stop_bound m p q skip STOP)|].
 split;[apply (accept_span_nonzero m p q skip (proj1 STOP))|exact ZERO].
Qed.
Lemma token_span_nonempty:forall m p q skip count,token_span m p q skip count ->0<count.
Proof.
 intros m p q skip count (SKIP & NZ & PREFIX & STOP).
 destruct (N.eq_dec count 0) as [ZERO|POS];[subst count|clear - POS;lia].
 unfold token_start in STOP;rewrite N.add_0_r,getmem_mod_l in STOP.
 destruct STOP as [ZERO|MEMBER];[exact (False_rect _ (NZ ZERO))|exact (False_rect _ ((proj2 SKIP) MEMBER))].
Qed.
Lemma token_span_prefix_nonzero:forall m p q skip count,
 token_span m p q skip count ->nonzero_prefix m p (skip+count).
Proof.
 intros m p q skip count (SKIP & NZ & SPAN);apply token_prefix_concat.
 - apply (accept_span_nonzero m p q skip (proj1 SKIP)).
 - apply (string_span_prefix_nonzero m (token_start p skip) q count (proj1 SPAN)).
Qed.
Lemma token_span_unique:forall m p q a b c d,
 token_span m p q a b ->token_span m p q c d ->a=c /\b=d.
Proof.
 intros m p q a b c d (AS & AN & AB) (CS & CN & CD).
 pose proof (accept_span_stop_unique m p q a c AS CS) as EQ;subst c;split;[reflexivity|].
 apply (string_span_stop_unique m (token_start p a) q b d AB CD).
Qed.
Lemma token_span_bounds:forall m p q skip count,token_span m p q skip count ->skip<2^32 /\count<2^32.
Proof.
 intros m p q skip count (SKIP & NZ & SPAN);split.
 - apply (accept_span_stop_bound m p q skip SKIP).
 - apply (string_span_stop_bound m (token_start p skip) q count SPAN).
Qed.
Lemma token_suffix_reads:forall m0 m p skip,
 nonzero_prefix m0 p skip ->span_prefix_reads m0 m p ->
 span_prefix_reads m0 m (token_start p skip).
Proof.
 intros m0 m p skip BEFORE READ count PREFIX;unfold token_start;rewrite !byte_add_mod.
 apply READ;apply (token_prefix_concat m0 p skip count BEFORE PREFIX).
Qed.
Lemma token_span_transport:forall m0 m p q skip count,
 span_prefix_reads m0 m p ->span_prefix_reads m0 m q ->
 token_span m p q skip count ->token_span m0 p q skip count.
Proof.
 intros m0 m p q skip count INPUT DELIM (SKIP & NZ & SPAN).
 pose proof (accept_span_stop_back m0 m p q skip INPUT DELIM SKIP) as ORIGINAL.
 split;[exact ORIGINAL|];split.
 - rewrite (INPUT skip (accept_span_nonzero m0 p q skip (proj1 ORIGINAL))) in NZ;exact NZ.
 - apply (span_stop_transport m0 m (token_start p skip) q count).
   + apply (token_suffix_reads m0 m p skip (accept_span_nonzero m0 p q skip (proj1 ORIGINAL)) INPUT).
   + exact DELIM.
   + exact SPAN.
Qed.
