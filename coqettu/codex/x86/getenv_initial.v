(* Exact initial getenv PIC frame and first strchrnul call arguments. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_deep_stack i386_calls i386_strings i386_binary_call strchrnul_support.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack getenv_i386 getenv_linked.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition getenv_got:N:=0xb4f9c.
Definition getenv_m1:=save4_registers.
Definition getenv_m2 s0:=setmem 32 LittleE 4 (getenv_m1 s0) (msub 32 (s0 R_ESP) 20) 0x501e0.
Definition getenv_m3 s0:=setmem 32 LittleE 4 (getenv_m2 s0) (msub 32 (s0 R_ESP) 40) 61.
Definition getenv_m4 s0:=setmem 32 LittleE 4 (getenv_m3 s0) (msub 32 (s0 R_ESP) 44) (cdecl_arg s0).
Definition getenv_search_entry s0:=setmem 32 LittleE 4 (getenv_m4 s0) (msub 32 (s0 R_ESP) 48) 0x501f5.
Definition getenv_exact_frame s0 m depth s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE.
Definition getenv_search_frame s0 sc:=getenv_exact_frame s0 (getenv_search_entry s0) 48 sc /\
 sc R_EDI=cdecl_arg s0 /\sc R_EBX=getenv_got /\sc R_ESI=s0 R_ESI /\sc R_EBP=s0 R_EBP.
Lemma getenv_search_memory_frame:forall s0,environment_memory_frame s0 (getenv_search_entry s0).
Proof.
 intro s0;unfold getenv_search_entry,getenv_m4,getenv_m3,getenv_m2,getenv_m1.
 do 4 (apply environment_stack_store_frame;[lia|lia|]);apply environment_saved4_frame.
Qed.
Lemma getenv_search_saved4:forall s0,models x86typctx s0 ->environment_saved4 s0 (getenv_search_entry s0).
Proof.
 intros s0 MDL;unfold getenv_search_entry,getenv_m4,getenv_m3,getenv_m2,getenv_m1.
 do 4 (apply environment_store_saved4;[lia|lia|]);apply environment_save4_initial;exact MDL.
Qed.
Lemma getenv_search_args:forall s0 sc,getenv_search_frame s0 sc ->cdecl_arg sc=cdecl_arg s0 /\strchrnul_char sc=61.
Proof.
 intros s0 sc [(MEM & SP & RD & WR) _];split.
 - unfold cdecl_arg at 1;rewrite MEM,SP;psimpl.
   unfold getenv_search_entry,getenv_m4;rewrite deep_saved_word_frame by lia.
   rewrite getmem_setmem by lia;apply N.mod_small;apply getmem_bound.
 - assert (CHAR:getmem 32 LittleE 4 (getenv_search_entry s0) (msub 32 (s0 R_ESP) 40)=61).
   { unfold getenv_search_entry,getenv_m4,getenv_m3;rewrite !deep_saved_word_frame by lia.
     rewrite getmem_setmem by lia;reflexivity. }
   apply (f_equal (fun v=>v mod 2^(1*8))) in CHAR;rewrite getmem_mod in CHAR.
   unfold strchrnul_char;rewrite MEM,SP;psimpl;exact CHAR.
Qed.
Lemma getenv_search_pre:forall s0 sc,getenv_pre s0 ->models x86typctx sc ->getenv_search_frame s0 sc ->strchrnul_pre sc.
Proof.
 intros s0 sc PRE MDL F;pose proof (getenv_search_args s0 sc F) as [ARG CHAR].
 split;[exact MDL|]. intros k PREFIX;rewrite ARG in PREFIX.
 destruct F as [(MEM & SP & RD & WR) _];rewrite MEM in PREFIX.
 pose proof (environment_name_prefix_back s0 (getenv_search_entry s0) k PRE (getenv_search_memory_frame s0) PREFIX) as ORIGINAL.
 destruct PRE as (_ & _ & _ & NAME & _);pose proof (NAME k ORIGINAL) as NO.
 rewrite SP,ARG;psimpl.
 change (~overlap 32 (environment_window s0) 48 (cdecl_arg s0+k) 4).
 eapply noverlap_shrink;[|exact NO];rewrite msub_diag;lia.
Qed.
