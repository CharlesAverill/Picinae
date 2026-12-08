(* memset specification, exact long-path stack seed and invariant generators. *)
Require Import Picinae_i386.
From Stdlib Require Import NArith Lia.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_bits i386_memory i386_byte_search i386_strings.
Import X86Notations.
Open Scope N.
From Picinae.coqettu.codex.x86 Require Import i386_byte_fill memset_i386.

Definition memset_char (s0:store):=getmem 32 LittleE 1 (s0 V_MEM32) (8+s0 R_ESP).
Definition memset_count (s0:store):=getmem 32 LittleE 4 (s0 V_MEM32) (12+s0 R_ESP).
Definition memset_pre (s0:store):=models x86typctx s0 /\ s0 R_DF=0 /\
  ~overlap 32 (s0 R_ESP) 16 (cdecl_arg s0) (memset_count s0).
Definition memset_seed (s0:store):=if 62<?memset_count s0 then
  setmem 32 LittleE 4 (s0 V_MEM32) (12+s0 R_ESP) (s0 R_EDI) else s0 V_MEM32.
Definition memset_result (s0:store) (m:memory):=
  (forall i,i<memset_count s0 ->getmem 32 LittleE 1 m (cdecl_arg s0+i)=memset_char s0) /\
  memory_region_frame (memset_seed s0) m (cdecl_arg s0) (memset_count s0).
Lemma memset_byte_bound:forall s0,memset_char s0<256.
Proof. intros;apply getmem_bound. Qed.
Lemma memset_count_bound:forall s0,memset_count s0<2^32.
Proof. intros;apply getmem_bound. Qed.
Lemma memset_seed_stack_word:forall s0 off,off<=8 ->
  getmem 32 LittleE 4 (memset_seed s0) (off+s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
  intros s0 off OFF. unfold memset_seed. destruct (62<?memset_count s0);[|reflexivity].
  apply getmem_noverlap. intros (i & j & I & J & EQ).
  replace (12+s0 R_ESP+i) with (s0 R_ESP+(12+i)) in EQ by lia.
  replace (12+s0 R_ESP+j) with (s0 R_ESP+(12+j)) in EQ by lia.
  replace (off+s0 R_ESP+i) with (s0 R_ESP+(off+i)) in EQ by lia.
  replace (off+s0 R_ESP+j) with (s0 R_ESP+(off+j)) in EQ by lia.
  apply (f_equal (fun a=>msub 32 a (s0 R_ESP))) in EQ. cbn beta in EQ.
  rewrite !msub_mod_l,!add_msub_l in EQ by reflexivity. rewrite !N.mod_small in EQ by lia. lia.
Qed.
Lemma memset_seed_saved_edi:forall s0,memset_pre s0 ->62<memset_count s0 ->
  getmem 32 LittleE 4 (memset_seed s0) (12+s0 R_ESP)=s0 R_EDI.
Proof.
  intros s0 [MDL [DF NO]] LONG. unfold memset_seed. rewrite (proj2 (N.ltb_lt _ _) LONG).
  rewrite getmem_setmem by lia. apply N.mod_small;exact (MDL R_EDI 32 eq_refl).
Qed.
Lemma memset_stack_word_frame:forall s0 m off,memset_pre s0 ->off<=12 ->
  memory_region_frame (memset_seed s0) m (cdecl_arg s0) (memset_count s0) ->
  getmem 32 LittleE 4 m (off+s0 R_ESP)=getmem 32 LittleE 4 (memset_seed s0) (off+s0 R_ESP).
Proof.
  intros s0 m off [_ [_ NO]] OFF FRAME. apply FRAME. apply noverlap_symmetry.
  rewrite N.add_comm. eapply noverlap_index_l;[exact NO|lia].
Qed.
Lemma memset_return_address:forall s0 m,memset_pre s0 ->memset_result s0 m ->
  getmem 32 LittleE 4 m (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
  intros s0 m PRE [FILL FRAME]. pose proof (memset_stack_word_frame s0 m 0 PRE ltac:(lia) FRAME) as RA.
  rewrite N.add_0_l in RA. rewrite RA. exact (memset_seed_stack_word s0 0 ltac:(lia)).
Qed.
Lemma memset_repeat32_lanes:forall c,c<256 ->word_byte_lanes (c*16843009) c 4.
Proof. intros c C i I. rewrite N.shiftr_div_pow2. apply repeated_byte32_lane;assumption. Qed.
Lemma memset_repeat16_lanes:forall c,c<256 ->word_byte_lanes (c*257) c 2.
Proof.
  intros c C i I. assert (i=0 \/ i=1) by lia. destruct H;subst i.
  - change ((c*257) mod 256=c). rewrite N.Div0.mul_mod,(N.mod_small c 256 C).
    change ((c*1) mod 256=c). rewrite N.mul_1_r. apply N.mod_small;exact C.
  - rewrite N.shiftr_div_pow2. change ((c*257/256) mod 256=c).
    replace (c*257) with (c*256+c) by lia. rewrite N.div_add_l by discriminate.
    rewrite N.div_small,N.add_0_r by exact C. apply N.mod_small;exact C.
Qed.

Lemma memset_short_result:forall s0 m lo hi,
  memset_count s0<=62 ->memset_count s0<=lo+hi ->
  byte_fill_state (s0 V_MEM32) m (cdecl_arg s0) (memset_char s0) (memset_count s0) lo hi ->memset_result s0 m.
Proof.
  intros s0 m lo hi SHORT DONE FILLED. unfold memset_result,memset_seed.
  rewrite (proj2 (N.ltb_ge _ _) SHORT). apply (byte_fill_finish _ _ _ _ _ lo hi DONE FILLED).
Qed.

Lemma memset_short_char:forall s0 m lo hi,
  memset_pre s0 ->byte_fill_state (s0 V_MEM32) m (cdecl_arg s0) (memset_char s0) (memset_count s0) lo hi ->
  getmem 32 LittleE 1 m (8+s0 R_ESP)=memset_char s0.
Proof.
  intros s0 m lo hi [_ [_ NO]] [_ FRAME]. unfold memset_char. apply FRAME.
  apply noverlap_symmetry. rewrite N.add_comm. eapply noverlap_index_l;[exact NO|apply N.leb_le;reflexivity].
Qed.

Definition memset_frame (s0 s:store):=
  s R_ESP=s0 R_ESP /\ s R_EBX=s0 R_EBX /\ s R_ESI=s0 R_ESI /\ s R_EBP=s0 R_EBP /\
  s A_READ=s0 A_READ /\ s A_WRITE=s0 A_WRITE /\ s R_DF=0.
Definition memset_dispatch (s0 s:store):=
  memset_frame s0 s /\ s R_EDI=s0 R_EDI /\ s V_MEM32=s0 V_MEM32 /\ s R_ECX=memset_count s0.
Definition memset_short (s0 s:store) lo bound (wide:bool):=
  memset_frame s0 s /\ s R_EDI=s0 R_EDI /\ s R_EAX=cdecl_arg s0 /\ s R_ECX=memset_count s0 /\
  bound<memset_count s0<=62 /\
  (if wide then s R_EDX=memset_char s0*16843009 else s R_EDX mod 2^16=memset_char s0*257) /\
  byte_fill_state (s0 V_MEM32) (s V_MEM32) (cdecl_arg s0) (memset_char s0) (memset_count s0) lo lo.
Definition memset_long_start (s0 s:store):=
  memset_frame s0 s /\ s R_ECX=memset_count s0 /\ s R_EDI=cdecl_arg s0 /\
  s R_EAX=memset_char s0*16843009 /\ 62<memset_count s0 /\
  byte_fill_state (memset_seed s0) (s V_MEM32) (cdecl_arg s0) (memset_char s0) (memset_count s0) 0 4.
Definition memset_align (s0 s:store):=
  memset_frame s0 s /\ s R_EAX=memset_char s0*16843009 /\62<memset_count s0 /\
  exists delta,delta<16 /\ s R_EDI=(cdecl_arg s0+delta) mod 2^32 /\
    s R_ECX=memset_count s0-delta /\
    byte_fill_state (memset_seed s0) (s V_MEM32) (cdecl_arg s0) (memset_char s0) (memset_count s0) delta 4.
Definition memset_repeat (s0 s:store):=
  memset_frame s0 s /\ s R_EAX=memset_char s0*16843009 /\62<memset_count s0 /\
  exists delta k,delta<16 /\ k<=(memset_count s0-delta)/4 /\
    s R_EDI=(cdecl_arg s0+delta+4*k) mod 2^32 /\ s R_ECX=(memset_count s0-delta)/4-k /\
    byte_fill_state (memset_seed s0) (s V_MEM32) (cdecl_arg s0) (memset_char s0) (memset_count s0) (delta+4*k) 4.
Definition memset_restore (s0 s:store):=memset_frame s0 s /\62<memset_count s0 /\memset_result s0 (s V_MEM32).
Definition memset_post (s0 s:store):=cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) (cdecl_arg s0) s /\ memset_result s0 (s V_MEM32).
Definition memset_invs (s0:store) (t:trace):option Prop:=
  match t with (Addr a,s)::_ => match a with
  |0x75e19=>Some (s=s0)
  |0x75e22=>Some (memset_dispatch s0 s /\memset_count s0<=62)
  |0x75e30=>Some (memset_short s0 s 0 0 false)
  |0x75e3b=>Some (memset_short s0 s 1 2 false)
  |0x75e49=>Some (memset_short s0 s 3 6 false)
  |0x75e54=>Some (memset_short s0 s 3 6 true)
  |0x75e60=>Some (memset_short s0 s 7 14 true)
  |0x75e73=>Some (memset_short s0 s 15 30 true)
  |0x75e8f=>Some (memset_post s0 s)
  |0x75e90=>Some (memset_dispatch s0 s /\62<memset_count s0)
  |0x75eaf=>Some (memset_align s0 s)
  |0x75eb2=>Some (memset_repeat s0 s)
  |0x75eb4=>Some (memset_restore s0 s)
  |0x75ebc=>Some (memset_post s0 s)
  |0x75ebd=>Some (memset_long_start s0 s)
  |_=>None end|_=>None end.
Definition memset_exit (t:trace):=at_address 0x75e8f t || at_address 0x75ebc t.
