(* The checked strchrnul callee: actual short-reject frame and original span result. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_deep_stack i386_strings i386_binary_call i386_byte_search strchrnul_support.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strcspn_search_entry s0 sc:=span_frame s0 64 sc /\strcspn_short s0 /\cdecl_arg sc=cdecl_arg s0 /\
 strchrnul_char sc=strcspn_char s0 /\getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP)=0x3f46e.
Lemma strcspn_search_pre:forall s0 sc,span_pre s0 ->models x86typctx sc ->strcspn_search_entry s0 sc ->strchrnul_pre sc.
Proof.
 intros s0 sc PRE MDL ((MF & SAVED & SP & DI & BP & RD & WR & DF) & SHORT & P & C & RA).
 split;[exact MDL|];intros k PREFIX;rewrite P in PREFIX.
 pose proof (span_input_prefix_back s0 (sc V_MEM32) k PRE MF PREFIX) as ORIGINAL.
 rewrite P,SP;psimpl;try rewrite <-msub_add_distr.
 apply (noverlap_shrink 32 (span_window s0) 112 (cdecl_arg s0+k) 4 (span_window s0) 48);[rewrite msub_diag;clear;lia|exact (proj1 (proj2 (proj2 PRE)) k ORIGINAL)].
Qed.
Lemma strcspn_search_memory_frame:forall s0 sc,strcspn_search_entry s0 sc ->span_memory_frame s0 (strchrnul_memory sc).
Proof.
 intros s0 sc ((MF & SAVED & SP & DI & BP & RD & WR & DF) & SHORT & P & C & RA).
 unfold strchrnul_memory,strchrnul_snapshot,strchrnul_m4,strchrnul_m3,strchrnul_m2,strchrnul_m1,save4_registers;
 destruct (strchrnul_char sc=?0);rewrite SP;psimpl;try rewrite <-!msub_add_distr;
 repeat (apply span_stack_store_frame;[clear;lia|clear;lia|]);exact MF.
Qed.
Lemma strcspn_search_memory_saved:forall s0 sc,strcspn_search_entry s0 sc ->span_saved s0 (strchrnul_memory sc).
Proof.
 intros s0 sc ((MF & SAVED & SP & DI & BP & RD & WR & DF) & SHORT & P & C & RA).
 unfold strchrnul_memory,strchrnul_snapshot,strchrnul_m4,strchrnul_m3,strchrnul_m2,strchrnul_m1,save4_registers;
 destruct (strchrnul_char sc=?0);rewrite SP;psimpl;try rewrite <-!msub_add_distr;
 repeat (apply span_store_saved;[clear;lia|clear;lia|]);exact SAVED.
Qed.
Lemma strcspn_search_result:forall s0 sc value,span_pre s0 ->strcspn_search_entry s0 sc ->strchrnul_result sc value ->
 exists k,string_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k /\value=(cdecl_arg s0+k) mod 2^32.
Proof.
 intros s0 sc value PRE ((MF & SAVED & SP & DI & BP & RD & WR & DF) & SHORT & P & C & RA) (k & [PREFIX MISS] & STOP & VALUE).
 rewrite P,C in MISS,STOP;rewrite P in PREFIX,VALUE.
 pose proof (span_input_prefix_back s0 (sc V_MEM32) k PRE MF PREFIX) as ORIGINAL.
 assert (READ:forall i,i<=k ->getmem 32 LittleE 1 (sc V_MEM32) (cdecl_arg s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+i)).
 { intros i I;apply span_input_read;[exact PRE|exact MF|]. intros j J;apply ORIGINAL;clear - I J;lia. }
 rewrite READ in STOP by (clear;lia).
 exists k;split;[|exact VALUE]. unfold strcspn_short,strcspn_char in SHORT,STOP,MISS.
 destruct SHORT as [EMPTY|SINGLE].
 - split.
   + intros i I;split;[exact (ORIGINAL i I)|apply reject_empty;exact EMPTY].
   + left;rewrite EMPTY in STOP;tauto.
 - destruct (N.eq_dec (getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0)) 0) as [EMPTY|NZ].
   + split.
     * intros i I;split;[exact (ORIGINAL i I)|apply reject_empty;exact EMPTY].
     * left;rewrite EMPTY in STOP;tauto.
   + split.
     * intros i I;split;[exact (ORIGINAL i I)|]. rewrite (reject_singleton _ _ SINGLE NZ).
       pose proof (MISS i I) as NE;rewrite READ in NE by (clear - I;lia);exact NE.
     * destruct STOP as [ZERO|MATCH];[left;exact ZERO|right;rewrite (reject_singleton _ _ SINGLE NZ);exact MATCH].
Qed.
