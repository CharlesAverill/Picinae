(* strncmp exact cursor snapshots, original-byte transport and invariant generators. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_bits i386_strings i386_compare i386_stringcmp
  i386_memory i386_deep_stack i386_stack4 i386_call_pair i386_byte_fill.
From Stdlib Require Import NArith ZArith Lia.
Import X86Notations.
Open Scope N.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_stringcmp strncmp_i386.

Definition strncmp_arg2 (s0:store):=getmem 32 LittleE 4 (s0 V_MEM32) (8+s0 R_ESP).
Definition strncmp_count (s0:store):=getmem 32 LittleE 4 (s0 V_MEM32) (12+s0 R_ESP).
Definition strncmp_window (s0:store):=msub 32 (s0 R_ESP) 20.
Definition strncmp_avoids (s0:store) p:=forall k,k<strncmp_count s0 ->nonzero_prefix (s0 V_MEM32) p k ->
  ~overlap 32 (strncmp_window s0) 36 (p+k) 1.
Definition strncmp_pre (s0:store):=models x86typctx s0 /\strncmp_avoids s0 (cdecl_arg s0) /\strncmp_avoids s0 (strncmp_arg2 s0).
Definition strncmp_memory (s0:store) (stop:option N):=match stop with
  |None=>save4_memory s0 None
  |Some k=>setmem 32 LittleE 4 (save4_memory s0 (Some (cdecl_arg s0+k))) (8+s0 R_ESP) (strncmp_arg2 s0+k) end.
Definition strncmp_frame (s0:store) (stop:option N) (s:store):=
  s V_MEM32=strncmp_memory s0 stop /\s R_ESP=strncmp_window s0 /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE.
Definition strncmp_outcome (s0:store) (stop:option N) value:=match stop with
  |None=>strncmp_count s0=0 /\value=0
  |Some k=>k<strncmp_count s0 /\string_equal_prefix (s0 V_MEM32) (cdecl_arg s0) (strncmp_arg2 s0) k /\
    (k+1=strncmp_count s0 \/getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)=0 \/
      getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)<>getmem 32 LittleE 1 (s0 V_MEM32) (strncmp_arg2 s0+k)) /\
    value=msub 32 (getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)) (getmem 32 LittleE 1 (s0 V_MEM32) (strncmp_arg2 s0+k)) end.
Lemma strncmp_count_bound:forall s0,strncmp_count s0<2^32.
Proof. intros;apply getmem_bound. Qed.
Lemma strncmp_memory_zero:forall s0,strncmp_memory s0 (Some 0)=save4_memory s0 (Some (cdecl_arg s0)).
Proof.
  intros s0. unfold strncmp_memory. rewrite !N.add_0_r.
  pose proof (save4_stack_word s0 (Some (cdecl_arg s0)) 8 ltac:(apply N.leb_le;reflexivity)) as READ.
  change (getmem 32 LittleE 4 (save4_memory s0 (Some (cdecl_arg s0))) (8+s0 R_ESP)=strncmp_arg2 s0) in READ.
  rewrite <-READ. apply setmem_getmem.
Qed.
Lemma strncmp_arg2_load:forall s0 k,
  getmem 32 LittleE 4 (strncmp_memory s0 (Some k)) (8+s0 R_ESP)=(strncmp_arg2 s0+k) mod 2^32.
Proof. intros;unfold strncmp_memory;rewrite getmem_setmem by (apply N.leb_le;reflexivity);reflexivity. Qed.
Lemma strncmp_positive_address:forall s0 off,
  (strncmp_window s0+(20+off)) mod 2^32=(off+s0 R_ESP) mod 2^32.
Proof. intros;unfold strncmp_window. rewrite msub_add_simpl_r_l,N.add_comm;reflexivity. Qed.
Lemma strncmp_positive_store:forall s0 m off value,
  setmem 32 LittleE 4 m (off+s0 R_ESP) value=
  setmem 32 LittleE 4 m (strncmp_window s0+(20+off)) value.
Proof.
  intros. rewrite <-(setmem_mod_l 32 LittleE 4 m (off+s0 R_ESP) value).
  rewrite <-strncmp_positive_address,setmem_mod_l. reflexivity.
Qed.
Lemma strncmp_descending_address:forall s0 depth,depth<=20 ->
  (strncmp_window s0+(20-depth)) mod 2^32=msub 32 (s0 R_ESP) depth.
Proof.
  intros s0 depth DEP. unfold strncmp_window.
  replace 20 with (depth+(20-depth)) at 1 by (clear - DEP;lia).
  rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt. reflexivity.
Qed.
Lemma strncmp_cells_disjoint:forall p a b,a<=64 ->b<=64 ->(a+4<=b \/b+4<=a) ->
  ~overlap 32 (p+a) 4 (p+b) 4.
Proof.
  intros p a b A B SEP (i & j & I & J & EQ).
  replace (p+a+i) with (p+(a+i)) in EQ by (clear - p a i;lia).
  replace (p+b+j) with (p+(b+j)) in EQ by (clear - p b j;lia).
  apply (f_equal (fun v=>msub 32 v p)) in EQ. cbn beta in EQ.
  rewrite !msub_mod_l,!add_msub_l in EQ by reflexivity.
  rewrite !N.mod_small in EQ by (clear - A B I J;lia).
  clear - EQ SEP I J;lia.
Qed.

Lemma strncmp_below_frame:forall s0 m value depth,4<=depth ->depth<=20 ->
  getmem 32 LittleE 4 (setmem 32 LittleE 4 m (8+s0 R_ESP) value) (msub 32 (s0 R_ESP) depth)=
  getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth).
Proof.
  intros s0 m value depth LO HI. rewrite (strncmp_positive_store s0 m 8 value).
  rewrite <-(strncmp_descending_address s0 depth HI),!getmem_mod_l.
  apply getmem_noverlap. apply strncmp_cells_disjoint;clear - LO HI;lia.
Qed.
Lemma strncmp_local_load:forall s0 k,
  getmem 32 LittleE 4 (strncmp_memory s0 (Some k)) (strncmp_window s0)=(cdecl_arg s0+k) mod 2^32.
Proof.
  intros s0 k. unfold strncmp_memory,strncmp_window.
  rewrite strncmp_below_frame by (apply N.leb_le;reflexivity). apply save4_local_load.
Qed.
Lemma strncmp_outer_word:forall s0 stop off,off<=12 ->(off+4<=8 \/12<=off) ->
  getmem 32 LittleE 4 (strncmp_memory s0 stop) (off+s0 R_ESP)=
  getmem 32 LittleE 4 (s0 V_MEM32) (off+s0 R_ESP).
Proof.
  intros s0 [k|] off OFF SEP;cbn [strncmp_memory].
  - rewrite getmem_noverlap;[apply save4_stack_word;exact OFF|].
    rewrite (N.add_comm 8 (s0 R_ESP)),(N.add_comm off (s0 R_ESP)).
    apply strncmp_cells_disjoint;clear - OFF SEP;lia.
  - apply save4_stack_word;exact OFF.
Qed.
Lemma strncmp_saved_word:forall s0 stop depth,4<=depth ->depth<=20 ->
  getmem 32 LittleE 4 (strncmp_memory s0 stop) (msub 32 (s0 R_ESP) depth)=
  getmem 32 LittleE 4 (save4_memory s0 (match stop with None=>None|Some k=>Some (cdecl_arg s0+k) end)) (msub 32 (s0 R_ESP) depth).
Proof.
  intros s0 [k|] depth LO HI;cbn [strncmp_memory];[apply strncmp_below_frame;assumption|reflexivity].
Qed.
Lemma strncmp_descending_store:forall s0 m depth value,depth<=20 ->
  setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth) value=
  setmem 32 LittleE 4 m (strncmp_window s0+(20-depth)) value.
Proof.
  intros s0 m depth value DEP.
  rewrite <-(strncmp_descending_address s0 depth DEP),setmem_mod_l. reflexivity.
Qed.
Lemma strncmp_below_store_frame:forall s0 m0 m depth value,depth<=20 ->
  memory_region_frame m0 m (strncmp_window s0) 36 ->
  memory_region_frame m0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth) value) (strncmp_window s0) 36.
Proof.
  intros s0 m0 m depth value DEP OLD. rewrite strncmp_descending_store by exact DEP.
  apply byte_fill_frame_store;[clear - DEP;lia|exact OLD].
Qed.
Lemma strncmp_above_store_frame:forall s0 m0 m value,
  memory_region_frame m0 m (strncmp_window s0) 36 ->
  memory_region_frame m0 (setmem 32 LittleE 4 m (8+s0 R_ESP) value) (strncmp_window s0) 36.
Proof.
  intros s0 m0 m value OLD. rewrite (strncmp_positive_store s0 m 8 value).
  apply byte_fill_frame_store;[apply N.leb_le;reflexivity|exact OLD].
Qed.
Lemma strncmp_memory_frame:forall s0 stop,
  memory_region_frame (s0 V_MEM32) (strncmp_memory s0 stop) (strncmp_window s0) 36.
Proof.
  intros s0 [k|];cbn [strncmp_memory];[apply strncmp_above_store_frame|];
    unfold save4_memory,save4_registers;
    repeat match goal with
    | |- memory_region_frame ?m0 (setmem 32 LittleE 4 ?m (msub 32 (?s R_ESP) ?depth) ?value) _ _ =>
      apply (strncmp_below_store_frame s m0 m depth value);[apply N.leb_le;reflexivity|]
    end;
    intros a len NO;reflexivity.
Qed.
Lemma strncmp_original_byte:forall s0 stop p k,
  strncmp_avoids s0 p ->k<strncmp_count s0 ->nonzero_prefix (s0 V_MEM32) p k ->
  getmem 32 LittleE 1 (strncmp_memory s0 stop) (p+k)=getmem 32 LittleE 1 (s0 V_MEM32) (p+k).
Proof.
  intros s0 stop p k AVOID K PREFIX. apply strncmp_memory_frame. exact (AVOID k K PREFIX).
Qed.

Lemma strncmp_above_below_disjoint:forall s0 depth,4<=depth ->depth<=20 ->
  ~overlap 32 (8+s0 R_ESP) 4 (msub 32 (s0 R_ESP) depth) 4.
Proof.
  intros s0 depth LO HI.
  rewrite <-(overlap_mod_l 32 (8+s0 R_ESP) 4 (msub 32 (s0 R_ESP) depth) 4).
  rewrite <-(strncmp_positive_address s0 8),overlap_mod_l.
  rewrite <-(strncmp_descending_address s0 depth HI),overlap_mod_r.
  apply strncmp_cells_disjoint;clear - LO HI;lia.
Qed.
Lemma strncmp_initial_memory:forall s0,
  setmem 32 LittleE 4 (strncmp_memory s0 None) (strncmp_window s0) (cdecl_arg s0)=strncmp_memory s0 (Some 0).
Proof.
  intros s0. rewrite strncmp_memory_zero. unfold strncmp_memory,save4_memory,strncmp_window. reflexivity.
Qed.
Lemma strncmp_replace_cursors:forall s0 k pnext qnext,
  setmem 32 LittleE 4
    (setmem 32 LittleE 4 (strncmp_memory s0 (Some k)) (strncmp_window s0) pnext)
    (8+s0 R_ESP) qnext=
  setmem 32 LittleE 4 (save4_memory s0 (Some pnext)) (8+s0 R_ESP) qnext.
Proof.
  intros s0 k pnext qnext. unfold strncmp_memory,save4_memory,strncmp_window.
  rewrite (setmem_swap 32 LittleE 4 4 _ (8+s0 R_ESP) (msub 32 (s0 R_ESP) 20)
    (strncmp_arg2 s0+k) pnext) by (apply strncmp_above_below_disjoint;apply N.leb_le;reflexivity).
  rewrite !call_setmem_shadow. reflexivity.
Qed.

Lemma strncmp_local_store_arg2:forall s0 m value,
  getmem 32 LittleE 4 (setmem 32 LittleE 4 m (strncmp_window s0) value) (8+s0 R_ESP)=
  getmem 32 LittleE 4 m (8+s0 R_ESP).
Proof.
  intros. apply getmem_noverlap.
  apply strncmp_above_below_disjoint;apply N.leb_le;reflexivity.
Qed.
Lemma strncmp_step_pointer:forall p k,
  (1+((p+k) mod 2^32)) mod 2^32=(p+(k+1)) mod 2^32.
Proof. intros. rewrite mp2_add_r. f_equal;lia. Qed.
Lemma strncmp_store_increment:forall m a p k,
  setmem 32 LittleE 4 m a (1+((p+k) mod 2^32))=setmem 32 LittleE 4 m a (p+(k+1)).
Proof.
  intros. rewrite <-(setmem_mod_r 32 LittleE 4 m a (1+((p+k) mod 2^32))).
  change (4*8) with 32. rewrite strncmp_step_pointer,setmem_mod_r;reflexivity.
Qed.
Lemma strncmp_advance_memory:forall s0 k,
  setmem 32 LittleE 4
    (setmem 32 LittleE 4 (strncmp_memory s0 (Some k)) (strncmp_window s0) (1+((cdecl_arg s0+k) mod 2^32)))
    (8+s0 R_ESP) (1+((strncmp_arg2 s0+k) mod 2^32))=strncmp_memory s0 (Some (k+1)).
Proof.
  intros. rewrite !strncmp_store_increment,strncmp_replace_cursors;reflexivity.
Qed.

Definition strncmp_a s0 k:=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k).
Definition strncmp_b s0 k:=getmem 32 LittleE 1 (s0 V_MEM32) (strncmp_arg2 s0+k).
Definition strncmp_prefix s0 k:=string_equal_prefix (s0 V_MEM32) (cdecl_arg s0) (strncmp_arg2 s0) k.
Definition strncmp_stop s0 k:=k+1=strncmp_count s0 \/strncmp_a s0 k=0 \/strncmp_a s0 k<>strncmp_b s0 k.
Definition strncmp_end s0:=(cdecl_arg s0+(strncmp_count s0-1)) mod 2^32.
Definition strncmp_at s0 k s:=strncmp_frame s0 (Some k) s /\s R_EBP=strncmp_end s0 /\k<strncmp_count s0 /\strncmp_prefix s0 k.
Definition strncmp_cursor s0 s:=exists k,strncmp_at s0 k s.
Definition strncmp_advance s0 s:=exists k,strncmp_frame s0 (Some k) s /\s R_EBP=strncmp_end s0 /\k+1<strncmp_count s0 /\strncmp_prefix s0 (k+1).
Definition strncmp_loaded s0 s:=exists k,strncmp_at s0 k s /\s R_EAX=strncmp_a s0 k /\s R_ECX=strncmp_b s0 k.
Definition strncmp_last s0 s:=exists k,strncmp_at s0 k s /\s R_EAX=strncmp_a s0 k /\s R_ECX=strncmp_b s0 k /\
  strncmp_a s0 k=strncmp_b s0 k /\strncmp_a s0 k<>0.
Definition strncmp_join s0 s:=exists k,strncmp_at s0 k s /\strncmp_stop s0 k /\s R_EAX=strncmp_a s0 k /\s R_ECX=strncmp_b s0 k.
Definition strncmp_restore s0 s:=exists stop,strncmp_frame s0 stop s /\strncmp_outcome s0 stop (s R_EAX).
Definition strncmp_post s0 s:=exists stop,cdecl_leaf_frame (s0[V_MEM32:=strncmp_memory s0 stop]) s /\strncmp_outcome s0 stop (s R_EAX).
Definition strncmp_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
  |0x76285=>Some (s=s0)
  |0x7628e=>Some (strncmp_frame s0 None s /\s R_EAX=0)
  |0x762a3=>Some (strncmp_advance s0 s)
  |0x762ac=>Some (strncmp_cursor s0 s)
  |0x762b9=>Some (strncmp_loaded s0 s)
  |0x762d1=>Some (strncmp_last s0 s)
  |0x762d6=>Some (strncmp_join s0 s)
  |0x762d8=>Some (strncmp_restore s0 s)
  |0x762df=>Some (strncmp_post s0 s)
  |_=>None end|_=>None end.
Definition strncmp_exit:=at_address 0x762df.
Lemma strncmp_endpoint:forall p n,0<n ->(msub 32 p 1+n) mod 2^32=(p+(n-1)) mod 2^32.
Proof.
  intros p n N. replace n with ((n-1)+1) at 1 by (clear - N;lia).
  rewrite msub_add_simpl_r_r;reflexivity.
Qed.
Lemma strncmp_last_pointer:forall p n k,n<2^32 ->k<n ->
  ((p+k) mod 2^32=(p+(n-1)) mod 2^32 <->k+1=n).
Proof.
  intros p n k N K. split.
  - intro EQ. apply (f_equal (fun v=>msub 32 v p)) in EQ. cbn beta in EQ.
    rewrite !msub_mod_l,!add_msub_l in EQ by reflexivity.
    rewrite !N.mod_small in EQ by (clear - N K;lia). clear - EQ K;lia.
  - intro EQ. replace (n-1) with k by (clear - EQ;lia). reflexivity.
Qed.
Lemma strncmp_a_bound:forall s0 k,strncmp_a s0 k<256.
Proof. intros;apply getmem_bound. Qed.
Lemma strncmp_b_bound:forall s0 k,strncmp_b s0 k<256.
Proof. intros;apply getmem_bound. Qed.
Lemma strncmp_outcome_result:forall s0 stop value,strncmp_outcome s0 stop value ->
  bounded_byte_string_result (s0 V_MEM32) (cdecl_arg s0) (strncmp_arg2 s0) (strncmp_count s0) value.
Proof.
  intros s0 [k|] value OUT;[right;exists k;exact OUT|left;exact OUT].
Qed.
