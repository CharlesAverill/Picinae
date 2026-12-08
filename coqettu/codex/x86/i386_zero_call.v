(* Zeroing-wrapper call snapshots, full memory frames and direction-flag transport. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_stack i386_deep_stack i386_unary_call i386_calls i386_memory
  memset_i386 memset_support memset_proof pc_thunk_bx_i386.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.

Definition zero_count s0:=getmem 32 LittleE 4 (s0 V_MEM32) (8+s0 R_ESP).
Definition zero_got:N:=0xb4f9c.
Definition zero_window s0:=msub 32 (s0 R_ESP) 32.
Definition zero_pre s0:=models x86typctx s0 /\s0 R_DF=0 /\
  ~overlap 32 (zero_window s0) 36 (cdecl_arg s0) (zero_count s0).
Definition zero_m1 s0:=save_ebx_memory s0.
Definition zero_m2 s0 tr:=unary_m2 s0 tr.
Definition zero_m3 s0 tr:=setmem 32 LittleE 4 (zero_m2 s0 tr) (msub 32 (s0 R_ESP) 20) (zero_count s0).
Definition zero_m4 s0 tr:=setmem 32 LittleE 4 (zero_m3 s0 tr) (msub 32 (s0 R_ESP) 24) 0.
Definition zero_m5 s0 tr:=setmem 32 LittleE 4 (zero_m4 s0 tr) (msub 32 (s0 R_ESP) 28) (cdecl_arg s0).
Definition zero_entry s0 tr cr:=setmem 32 LittleE 4 (zero_m5 s0 tr) (zero_window s0) cr.
Definition zero_seed s0 tr cr:=if 62<?zero_count s0 then
  setmem 32 LittleE 4 (zero_entry s0 tr cr) (msub 32 (s0 R_ESP) 20) (s0 R_EDI) else zero_entry s0 tr cr.
Definition zero_result s0 tr cr m:=
  (forall i,i<zero_count s0 ->getmem 32 LittleE 1 m (cdecl_arg s0+i)=0) /\
  memory_region_frame (zero_seed s0 tr cr) m (cdecl_arg s0) (zero_count s0).
Definition zero_frame s0 m depth s:=unary_frame s0 m depth s /\s R_DF=0.
Lemma zero_count_bound:forall s0,zero_count s0<2^32.
Proof. intros;apply getmem_bound. Qed.
Lemma zero_m2_stack:forall s0 tr off,off<=8 ->
  getmem 32 LittleE 4 (zero_m2 s0 tr) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof. intros;apply unary_m2_stack;assumption. Qed.
Lemma zero_entry_dest:forall s0 tr cr,
  getmem 32 LittleE 4 (zero_entry s0 tr cr) (msub 32 (s0 R_ESP) 28)=cdecl_arg s0.
Proof.
  intros. unfold zero_entry,zero_window,zero_m5.
  rewrite deep_saved_word_frame by lia. rewrite getmem_setmem by lia.
  apply N.mod_small;apply getmem_bound.
Qed.
Lemma zero_entry_count:forall s0 tr cr,
  getmem 32 LittleE 4 (zero_entry s0 tr cr) (msub 32 (s0 R_ESP) 20)=zero_count s0.
Proof.
  intros. unfold zero_entry,zero_window,zero_m5,zero_m4,zero_m3.
  rewrite !deep_saved_word_frame by lia. rewrite getmem_setmem by lia.
  apply N.mod_small;apply getmem_bound.
Qed.
Lemma zero_entry_zero_word:forall s0 tr cr,
  getmem 32 LittleE 4 (zero_entry s0 tr cr) (msub 32 (s0 R_ESP) 24)=0.
Proof.
  intros. unfold zero_entry,zero_window,zero_m5,zero_m4.
  rewrite !deep_saved_word_frame by lia. rewrite getmem_setmem by lia;reflexivity.
Qed.
Lemma zero_entry_char:forall s0 tr cr,
  getmem 32 LittleE 1 (zero_entry s0 tr cr) (msub 32 (s0 R_ESP) 24)=0.
Proof.
  intros s0 tr cr. pose proof (zero_entry_zero_word s0 tr cr) as WORD.
  apply (f_equal (fun v=>v mod 2^(1*8))) in WORD. rewrite getmem_mod in WORD;exact WORD.
Qed.
Lemma zero_entry_ra:forall s0 tr cr,cr<2^32 ->
  getmem 32 LittleE 4 (zero_entry s0 tr cr) (zero_window s0)=cr.
Proof. intros. unfold zero_entry;rewrite getmem_setmem by lia;apply N.mod_small;assumption. Qed.
Lemma zero_callee_args:forall s0 tr cr sc,zero_frame s0 (zero_entry s0 tr cr) 32 sc ->
  cdecl_arg sc=cdecl_arg s0 /\memset_char sc=0 /\memset_count sc=zero_count s0.
Proof.
  intros s0 tr cr sc [(MEM & SP & SI & DI & BP & RD & WR) DF].
  unfold cdecl_arg at 1. unfold memset_char,memset_count. rewrite MEM,SP;psimpl.
  split;[apply zero_entry_dest|]. split;[apply zero_entry_char|apply zero_entry_count].
Qed.
Lemma zero_callee_pre:forall s0 tr cr sc,zero_pre s0 ->models x86typctx sc ->
  zero_frame s0 (zero_entry s0 tr cr) 32 sc ->memset_pre sc.
Proof.
  intros s0 tr cr sc [_ [_ NO]] MDL FRAME.
  destruct (zero_callee_args s0 tr cr sc FRAME) as (P & C & N).
  destruct FRAME as [(MEM & SP & SI & DI & BP & RD & WR) DF].
  unfold memset_pre. rewrite P,N,SP. split;[exact MDL|]. split;[exact DF|].
  fold (zero_window s0). apply noverlap_shrink with (a1:=zero_window s0) (len1:=36);[rewrite msub_diag;apply N.leb_le;reflexivity|exact NO].
Qed.
Lemma zero_callee_seed:forall s0 tr cr sc,zero_frame s0 (zero_entry s0 tr cr) 32 sc ->
  memset_seed sc=zero_seed s0 tr cr.
Proof.
  intros s0 tr cr sc FRAME. destruct (zero_callee_args s0 tr cr sc FRAME) as (P & C & N).
  destruct FRAME as [(MEM & SP & SI & DI & BP & RD & WR) DF].
  unfold memset_seed,zero_seed. rewrite N,MEM,SP,DI. psimpl;reflexivity.
Qed.
Lemma zero_callee_result:forall s0 tr cr sc m,zero_frame s0 (zero_entry s0 tr cr) 32 sc ->
  memset_result sc m ->zero_result s0 tr cr m.
Proof.
  intros s0 tr cr sc m FRAME RESULT. destruct (zero_callee_args s0 tr cr sc FRAME) as (P & C & N).
  unfold memset_result in RESULT. rewrite P,C,N,(zero_callee_seed s0 tr cr sc FRAME) in RESULT. exact RESULT.
Qed.
Lemma zero_descending_address:forall s0 depth,depth<=32 ->
  (zero_window s0+(32-depth)) mod 2^32=msub 32 (s0 R_ESP) depth.
Proof.
  intros s0 depth DEP. unfold zero_window.
  replace 32 with (depth+(32-depth)) at 2 by (clear - DEP;lia).
  rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt;reflexivity.
Qed.
Lemma zero_protected_word:forall s0 depth,zero_pre s0 ->depth<=32 ->
  ~overlap 32 (cdecl_arg s0) (zero_count s0) (msub 32 (s0 R_ESP) depth) 4.
Proof.
  intros s0 depth [_ [_ NO]] DEP. apply noverlap_symmetry.
  rewrite <-(zero_descending_address s0 depth DEP),overlap_mod_l.
  eapply noverlap_index_l;[exact NO|clear - DEP;lia].
Qed.
Lemma zero_result_word:forall s0 tr cr m depth,zero_pre s0 ->depth<=32 ->zero_result s0 tr cr m ->
  getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (zero_seed s0 tr cr) (msub 32 (s0 R_ESP) depth).
Proof.
  intros s0 tr cr m depth PRE DEP [_ FRAME]. apply FRAME. apply zero_protected_word;assumption.
Qed.
Lemma zero_seed_bx:forall s0 tr cr,s0 R_EBX<2^32 ->
  getmem 32 LittleE 4 (zero_seed s0 tr cr) (msub 32 (s0 R_ESP) 4)=s0 R_EBX.
Proof.
  intros s0 tr cr BX. unfold zero_seed. destruct (62<?zero_count s0);
    unfold zero_entry,zero_window,zero_m5,zero_m4,zero_m3,zero_m2,unary_m2,unary_m1;
    rewrite !deep_saved_word_frame by lia;apply saved_ebx_load;exact BX.
Qed.
Lemma zero_seed_outer_word:forall s0 tr cr off,off<=8 ->
  getmem 32 LittleE 4 (zero_seed s0 tr cr) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
  intros s0 tr cr off OFF. unfold zero_seed. destruct (62<?zero_count s0);
    unfold zero_entry,zero_window,zero_m5,zero_m4,zero_m3,zero_m2,unary_m2,unary_m1,save_ebx_memory;
    rewrite (N.add_comm off (s0 R_ESP)),!deep_stack_word_frame by (clear - OFF;lia);reflexivity.
Qed.
Lemma zero_seed_ra:forall s0 tr cr,
  getmem 32 LittleE 4 (zero_seed s0 tr cr) (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
  intros. pose proof (zero_seed_outer_word s0 tr cr 0 ltac:(apply N.leb_le;reflexivity)) as RA.
  rewrite N.add_0_l in RA;exact RA.
Qed.
Lemma zero_memset_supported:forall sc,code_supported memset_i386 (memset_invs sc) memset_exit.
Proof.
  intros sc [|[[a|i] s] t] NO;try (split;reflexivity).
  unfold memset_i386 in NO. unfold memset_invs,memset_exit,at_address.
  destruct a as [|a];[split;reflexivity|].
  repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.

Lemma zero_ret_df:forall sr c2 s2 x,
  exec_stmt x86typctx sr i386_ret c2 s2 x ->sr R_DF=0 ->(reset_temps sr s2) R_DF=0.
Proof.
  intros sr c2 s2 x XS DF. unfold i386_ret in XS.
  ISA_step_and_simplify XS. destruct XS as [STORE JUMP]. rewrite STORE;psimpl;exact DF.
Qed.

Lemma zero_ret_step_df:forall p ret s x s',
  p s ret=Some (1,i386_ret) ->s R_DF=0 ->can_step p ((x,s'),(Addr ret,s)) ->s' R_DF=0.
Proof.
  intros p ret s x s' LOOK DF STEP. inversion STEP;subst.
  rewrite LOOK in LU. injection LU as SZ CODE. subst sz q.
  exact (zero_ret_df s c' s'0 x0 XS DF).
Qed.

Lemma zero_memset_return:forall s0 tr cr sc sr x se,
  zero_pre s0 ->cr<2^32 ->models x86typctx sc ->
  zero_frame s0 (zero_entry s0 tr cr) 32 sc ->sc R_EBX=zero_got ->
  memset_post sc sr ->cdecl_returned (sc[V_MEM32:=sr V_MEM32]) (cdecl_arg sc) x se ->se R_DF=0 ->
  x=Addr cr /\zero_frame s0 (sr V_MEM32) 28 se /\se R_EBX=zero_got /\se R_EAX=cdecl_arg s0 /\
    zero_result s0 tr cr (sr V_MEM32).
Proof.
  intros s0 tr cr sc sr x se PRE CR MDL FRAME BX [MPOST RESULT] RETURN DF.
  pose proof (zero_callee_pre s0 tr cr sc PRE MDL FRAME) as CPRE.
  pose proof (memset_return_address sc (sr V_MEM32) CPRE RESULT) as RA.
  pose proof (zero_callee_result s0 tr cr sc (sr V_MEM32) FRAME RESULT) as ZRESULT.
  destruct (zero_callee_args s0 tr cr sc FRAME) as (P & C & N).
  destruct FRAME as [(MEM & SP & SI & DI & BP & RD & WR) CDF].
  rewrite MEM,SP in RA. fold (zero_window s0) in RA. rewrite (zero_entry_ra s0 tr cr CR) in RA.
  unfold cdecl_returned in RETURN. simpl_stores in RETURN. rewrite P,SP,BX,SI,DI,BP,RD,WR in RETURN.
  destruct RETURN as (PC & AX & ESP & MM & EBX & ESI & EDI & EBP & READ & WRITE).
  fold (zero_window s0) in PC. rewrite RA in PC. split;[exact PC|]. split.
  - unfold zero_frame,unary_frame. rewrite MM,ESP,ESI,EDI,EBP,READ,WRITE,DF;psimpl.
    repeat split;reflexivity.
  - split;[exact EBX|]. split;[exact AX|exact ZRESULT].
Qed.

