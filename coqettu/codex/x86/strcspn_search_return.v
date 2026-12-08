Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory strchrnul_support.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_support strcspn_short_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strcspn_search_return:forall s0 sc value x se,span_pre s0 ->strcspn_search_entry s0 sc ->strchrnul_result sc value ->
 cdecl_returned (sc[V_MEM32:=strchrnul_memory sc]) value x se ->se R_DF=0 ->x=Addr 0x3f46e /\strcspn_stop s0 60 se.
Proof.
 intros s0 sc value x se PRE F RESULT RETURN DF.
 pose proof (strcspn_search_memory_frame s0 sc F) as MF.
 pose proof (strcspn_search_memory_saved s0 sc F) as SAVED.
 destruct (strcspn_search_result s0 sc value PRE F RESULT) as (k & STOP & VALUE).
 destruct F as ((OLD & OSAVE & SP & DI & BP & RD & WR & CDF) & SHORT & P & C & RA).
 unfold cdecl_returned in RETURN;simpl_stores in RETURN.
 destruct RETURN as (PC & AX & ESP & MM & EBX & ESI & EDI & EBP & READ & WRITE).
 pose proof (strchrnul_snapshot_stack sc (strchrnul_char sc=?0) 0 ltac:(clear;lia)) as SAVERA;rewrite N.add_0_l in SAVERA.
 change (x=Addr (getmem 32 LittleE 4 (strchrnul_memory sc) (sc R_ESP))) in PC.
 unfold strchrnul_memory in PC;rewrite SAVERA,RA in PC;split;[exact PC|].
 unfold strcspn_stop,span_frame;rewrite MM,ESP,EDI,EBP,READ,WRITE,SP,DI,BP,RD,WR;psimpl.
 exists k;split.
 - split;[exact MF|]. split;[exact SAVED|]. repeat split;first[assumption|reflexivity].
 - split;[rewrite AX;exact VALUE|exact STOP].
Qed.
