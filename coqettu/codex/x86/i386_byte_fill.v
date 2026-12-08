(* Homogeneous byte stores, contiguous word blocks and full-width loop arithmetic. *)
Require Import Picinae_i386.
From Stdlib Require Import NArith Lia.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_bits i386_memory i386_byte_search i386_strings.
Import X86Notations.
Open Scope N.

Definition byte_fill_edges (m:memory) (p c n lo hi:N):=forall i,i<n ->i<lo \/ n-hi<=i ->getmem 32 LittleE 1 m (p+i)=c.
Definition word_byte_lanes (word c width:N):=forall j,j<width ->N.shiftr word (j*8) mod 256=c.
Lemma fill_store_inside:forall m p off width word c i,
  width<=2^32 ->word_byte_lanes word c width ->off<=i<off+width ->
  getmem 32 LittleE 1 (setmem 32 LittleE width m (p+off) word) (p+i)=c.
Proof.
  intros m p off width word c i WIDTH LANES I. rewrite getmem_1.
  replace (p+i) with ((p+off)+(i-off)) by lia.
  rewrite setmem_byte by lia. apply LANES;lia.
Qed.
Lemma fill_store_outside:forall m p n off width word i,
  n<=2^32 ->off+width<=n ->i<n ->(i<off \/ off+width<=i) ->
  getmem 32 LittleE 1 (setmem 32 LittleE width m (p+off) word) (p+i)=getmem 32 LittleE 1 m (p+i).
Proof.
  intros m p n off width word i N FIT I OUT. apply getmem_noverlap.
  intros (u & v & U & V & EQ). assert (v=0) by lia. subst v. rewrite N.add_0_r in EQ.
  replace (p+off+u) with (p+(off+u)) in EQ by lia.
  apply (f_equal (fun a=>msub 32 a p)) in EQ. cbn beta in EQ.
  rewrite !msub_mod_l,!add_msub_l in EQ by reflexivity. rewrite !N.mod_small in EQ by lia. lia.
Qed.
Lemma byte_edges_store:forall m p c n lo hi off width word lo' hi',
  n<=2^32 ->off+width<=n ->word_byte_lanes word c width ->byte_fill_edges m p c n lo hi ->
  (forall i,i<n ->i<lo' \/ n-hi'<=i ->(i<lo \/ n-hi<=i) \/ off<=i<off+width) ->
  byte_fill_edges (setmem 32 LittleE width m (p+off) word) p c n lo' hi'.
Proof.
  intros m p c n lo hi off width word lo' hi' N FIT LANES OLD COVER i I EDGE.
  destruct (N.le_gt_cases off i) as [LO|LO];destruct (N.lt_ge_cases i (off+width)) as [HI|HI].
  - apply fill_store_inside;[lia|exact LANES|lia].
  - rewrite fill_store_outside with (n:=n) by lia. apply OLD;[exact I|].
    destruct (COVER i I EDGE) as [YES|BAD];[exact YES|lia].
  - rewrite fill_store_outside with (n:=n) by lia. apply OLD;[exact I|].
    destruct (COVER i I EDGE) as [YES|BAD];[exact YES|lia].
  - lia.
Qed.
Lemma byte_edges_complete:forall m p c n lo hi,
  byte_fill_edges m p c n lo hi ->n<=lo+hi ->forall i,i<n ->getmem 32 LittleE 1 m (p+i)=c.
Proof. intros m p c n lo hi F N i I. apply F;[exact I|]. destruct (N.lt_ge_cases i lo);[left|right];lia. Qed.
Lemma byte_edges_weaken:forall m p c n lo hi lo' hi',
  lo'<=lo ->hi'<=hi ->byte_fill_edges m p c n lo hi ->byte_fill_edges m p c n lo' hi'.
Proof. intros m p c n lo hi lo' hi' LO HI F i I E. apply F;[exact I|]. destruct E;[left|right];lia. Qed.
Lemma byte_fill_frame_store:forall m0 m p n off width word,
  off+width<=n ->memory_region_frame m0 m p n ->
  memory_region_frame m0 (setmem 32 LittleE width m (p+off) word) p n.
Proof.
  intros m0 m p n off width word FIT FRAME a len NO. rewrite getmem_noverlap.
  - apply FRAME;exact NO.
  - apply noverlap_symmetry. eapply noverlap_index_l;[exact NO|exact FIT].
Qed.

Definition fill_move_dl (w c:N):=N.lor c (N.land w 4294967040).
Definition fill_move_dh (w c:N):=N.lor (N.shiftl c 8) (N.land w 4294902015).
Lemma fill_dl_byte:forall w c,c<256 ->fill_move_dl w c mod 256=c.
Proof.
  intros w c C. unfold fill_move_dl. change 256 with (2^8).
  rewrite N_lor_mod_pow2,N_land_mod_pow2,(N.mod_small c (2^8) C).
  change (N.lor c (N.land (w mod 256) 0)=c). rewrite N.land_0_r,N.lor_0_r;reflexivity.
Qed.
Lemma fill_dh_low16:forall w c,c<256 ->
  fill_move_dh (fill_move_dl w c) c mod 2^16=c*257.
Proof.
  intros w c C. unfold fill_move_dh,fill_move_dl.
  rewrite N_lor_mod_pow2,N_land_mod_pow2,N_lor_mod_pow2,N_land_mod_pow2.
  assert (CB:c mod 2^16=c) by (apply N.mod_small;lia).
  assert (SH:N.shiftl c 8 mod 2^16=N.shiftl c 8).
  { apply N.mod_small. rewrite N.shiftl_mul_pow2;nia. }
  rewrite CB,SH.
  change (N.lor (N.shiftl c 8) (N.land (N.lor c (N.land (w mod 65536) 65280)) 255)=c*257).
  rewrite N.land_lor_distr_l,<-N.land_assoc.
  change (N.lor (N.shiftl c 8) (N.lor (N.land c 255) (N.land (w mod 65536) 0))=c*257).
  rewrite N.land_0_r,N.lor_0_r.
  replace 255 with (N.ones 8) by reflexivity. rewrite N.land_ones,(N.mod_small c (2^8) C).
  change (cbits c 8 c=c*257). rewrite cbits_add by exact C. nia.
Qed.
Lemma fill_expand_word:forall w c,c<256 ->w mod 2^16=c*257 ->
  fill_move_dh (fill_move_dl ((N.shiftl w 16) mod 2^32) c) c=c*16843009.
Proof.
  intros w c C LOW. unfold fill_move_dh,fill_move_dl.
  rewrite N.land_lor_distr_l.
  rewrite <-N.land_assoc.
  assert (MASKLO:N.land c 4294902015=c).
  { rewrite <-(N.mod_small c (2^8) C) at 1.
    rewrite N_land_mod_pow2_move. change (N.land c (N.ones 8)=c).
    rewrite N.land_ones. apply N.mod_small;exact C. }
  rewrite MASKLO. change (N.land 4294967040 4294902015) with 4294901760.
  rewrite (shift_mod w 16 32) by lia. change (32-16) with 16. rewrite LOW.
  assert (B:(N.shiftl (c*257) 16)<2^32).
  { rewrite N.shiftl_mul_pow2;nia. }
  rewrite (N.mod_small _ _ B).
  change 4294901760 with (N.shiftl (N.ones 16) 16).
  rewrite <-N.shiftl_land,N.land_ones.
  rewrite N.mod_small by nia.
  rewrite (N.lor_comm c (N.shiftl (c*257) 16)),N.lor_assoc.
  rewrite (N.lor_comm (N.shiftl c 8) (N.shiftl (c*257) 16)),<-N.lor_assoc.
  change (cbits (c*257) 16 (cbits c 8 c)=c*16843009).
  rewrite !cbits_add by (rewrite ?cbits_add by exact C;nia). nia.
Qed.

Definition byte_fill_state (seed m:memory) p c n lo hi:=
  byte_fill_edges m p c n lo hi /\ memory_region_frame seed m p n.
Lemma byte_fill_initial:forall seed p c n,byte_fill_state seed seed p c n 0 0.
Proof.
  intros;split;[intros i I E;lia|intros a len NO;reflexivity].
Qed.
Lemma byte_fill_head:forall seed m p c n lo hi width word,
  n<=2^32 ->lo+width<=n ->word_byte_lanes word c width ->
  byte_fill_state seed m p c n lo hi ->
  byte_fill_state seed (setmem 32 LittleE width m (p+lo) word) p c n (lo+width) hi.
Proof.
  intros seed m p c n lo hi width word N FIT LANES [OLD FRAME]. split.
  - eapply byte_edges_store;[exact N|exact FIT|exact LANES|exact OLD|].
    intros i I [HEAD|TAIL];[|left;right;exact TAIL].
    destruct (N.lt_ge_cases i lo);[left;left|right];lia.
  - apply byte_fill_frame_store;assumption.
Qed.
Lemma byte_fill_tail:forall seed m p c n lo hi width word,
  n<=2^32 ->hi+width<=n ->word_byte_lanes word c width ->
  byte_fill_state seed m p c n lo hi ->
  byte_fill_state seed (setmem 32 LittleE width m (p+(n-hi-width)) word) p c n lo (hi+width).
Proof.
  intros seed m p c n lo hi width word N FIT LANES [OLD FRAME]. split.
  - eapply byte_edges_store;[exact N|lia|exact LANES|exact OLD|].
    intros i I [HEAD|TAIL];[left;left;exact HEAD|].
    destruct (N.le_gt_cases (n-hi) i);[left;right|right];lia.
  - apply byte_fill_frame_store;[lia|exact FRAME].
Qed.
Lemma byte_fill_finish:forall seed m p c n lo hi,
  n<=lo+hi ->byte_fill_state seed m p c n lo hi ->
  (forall i,i<n ->getmem 32 LittleE 1 m (p+i)=c) /\ memory_region_frame seed m p n.
Proof. intros seed m p c n lo hi N [FILL FRAME];split;[eapply byte_edges_complete;eassumption|exact FRAME]. Qed.
Lemma byte_fill_weaken:forall seed m p c n lo hi lo' hi',
  lo'<=lo ->hi'<=hi ->byte_fill_state seed m p c n lo hi ->byte_fill_state seed m p c n lo' hi'.
Proof. intros seed m p c n lo hi lo' hi' LO HI [FILL FRAME];split;[eapply byte_edges_weaken;eassumption|exact FRAME]. Qed.

Lemma fill_concat_lanes:forall upper lower c lo hi,
  lower<2^(lo*8) ->word_byte_lanes lower c lo ->word_byte_lanes upper c hi ->
  word_byte_lanes (cbits upper (lo*8) lower) c (lo+hi).
Proof.
  intros upper lower c lo hi LOW LL UL j J. unfold cbits. rewrite N.shiftr_lor. change 256 with (2^8).
  destruct (N.lt_ge_cases j lo) as [LEFT|RIGHT].
  - rewrite N.shiftr_shiftl_l by lia. rewrite N_lor_mod_pow2.
    assert (ZERO:(upper << (lo*8-j*8)) mod 2^8=0).
    { replace (lo*8-j*8) with ((lo*8-j*8-8)+8) by lia.
      rewrite <-N.shiftl_shiftl. apply shiftl_mod_0. }
    rewrite ZERO,N.lor_0_l. apply LL;exact LEFT.
  - rewrite N.shiftr_shiftl_r by lia.
    assert (ZERO:lower >> (j*8)=0).
    { rewrite N.shiftr_div_pow2. apply N.div_small. eapply N.lt_le_trans;[exact LOW|].
      apply N.pow_le_mono_r;lia. }
    rewrite ZERO,N.lor_0_r. replace (j*8-lo*8) with ((j-lo)*8) by lia. apply UL;lia.
Qed.
Definition fill_block2 (m:memory) a w:=setmem 32 LittleE 4 (setmem 32 LittleE 4 m a w) (a+4) w.
Definition fill_word2 w:=cbits w 32 w.
Lemma fill_block2_merge:forall m a w,w<2^32 ->fill_block2 m a w=setmem 32 LittleE 8 m a (fill_word2 w).
Proof.
  intros m a w W. unfold fill_block2,fill_word2. rewrite setmem_merge.
  change (4*8) with 32. rewrite N.mod_small by exact W. reflexivity.
Qed.
Lemma fill_word2_lanes:forall w c,w<2^32 ->word_byte_lanes w c 4 ->word_byte_lanes (fill_word2 w) c 8.
Proof. intros w c W L. change (word_byte_lanes (cbits w (4*8) w) c (4+4)). apply fill_concat_lanes;assumption. Qed.
Lemma fill_word2_bound:forall w,w<2^32 ->fill_word2 w<2^64.
Proof. intros w W. unfold fill_word2. change 64 with (32+32). apply concat_bound;assumption. Qed.
Definition fill_block4 (m:memory) a w:=fill_block2 (fill_block2 m a w) (a+8) w.
Definition fill_word4 w:=cbits (fill_word2 w) 64 (fill_word2 w).
Lemma fill_block4_merge:forall m a w,w<2^32 ->fill_block4 m a w=setmem 32 LittleE 16 m a (fill_word4 w).
Proof.
  intros m a w W. unfold fill_block4. rewrite !fill_block2_merge by exact W.
  rewrite setmem_merge. change (8*8) with 64. rewrite N.mod_small by (apply fill_word2_bound;exact W).
  reflexivity.
Qed.
Lemma fill_word4_lanes:forall w c,w<2^32 ->word_byte_lanes w c 4 ->word_byte_lanes (fill_word4 w) c 16.
Proof.
  intros w c W L. change (word_byte_lanes (cbits (fill_word2 w) (8*8) (fill_word2 w)) c (8+8)).
  apply fill_concat_lanes;[apply fill_word2_bound|apply fill_word2_lanes|apply fill_word2_lanes];assumption.
Qed.

Lemma fill_low16_byte:forall w c,c<256 ->w mod 2^16=c*257 ->w mod 256=c.
Proof.
  intros w c C WORD. change 256 with (2^8).
  pose proof (mp2_mod_mod_min w 16 8) as MOD.
  change (w mod 2^16 mod 2^8=w mod 2^8) in MOD.
  rewrite <-MOD,WORD.
  change ((c*257) mod 256=c).
  rewrite N.Div0.mul_mod,(N.mod_small c 256 C).
  change ((c*1) mod 256=c). rewrite N.mul_1_r. apply N.mod_small;exact C.
Qed.
Lemma fill_single_lane:forall w c,w mod 256=c ->word_byte_lanes w c 1.
Proof. intros w c BYTE j J. assert (j=0) by lia. subst j. change (w mod 256=c);exact BYTE. Qed.
Lemma fill_tail_address:forall m p n off width w,off<=n ->
  setmem 32 LittleE width m (msub 32 p off+n) w=setmem 32 LittleE width m (p+(n-off)) w.
Proof.
  intros m p n off width w FIT.
  rewrite <-(setmem_mod_l 32 LittleE width m (msub 32 p off+n) w).
  replace n with ((n-off)+off) at 1 by lia.
  rewrite msub_add_simpl_r_r,setmem_mod_l. reflexivity.
Qed.
Lemma byte_fill_pair:forall seed m p c n lo width word,
  n<=2^32 ->lo+width<=n ->word_byte_lanes word c width ->byte_fill_state seed m p c n lo lo ->
  byte_fill_state seed (setmem 32 LittleE width (setmem 32 LittleE width m (p+lo) word) (p+(n-lo-width)) word) p c n (lo+width) (lo+width).
Proof.
  intros seed m p c n lo width word N FIT L OLD.
  apply byte_fill_tail;[exact N|exact FIT|exact L|].
  apply byte_fill_head;assumption.
Qed.

Lemma fill_mod_lanes:forall w pattern c width,
  w mod 2^(width*8)=pattern ->word_byte_lanes pattern c width ->word_byte_lanes w c width.
Proof.
  intros w pattern c width WORD LANES j J.
  pose proof (xbits_split2 0 (j*8) (j*8+8) (width*8) w pattern
    ltac:(clear - j width J;lia) ltac:(clear - j width J;lia) ltac:(clear - j width J;lia) ltac:(rewrite xbits_0_i;exact WORD)) as SL.
  rewrite !N.sub_0_r in SL. unfold xbits in SL.
  replace (j*8+8-j*8) with 8 in SL by (clear - j;lia).
  change 256 with (2^8). rewrite SL. exact (LANES j J).
Qed.

Lemma fill_block2_pair:forall seed m p c n lo w,
  n<=2^32 ->lo+8<=n ->w<2^32 ->word_byte_lanes w c 4 ->byte_fill_state seed m p c n lo lo ->
  byte_fill_state seed (fill_block2 (fill_block2 m (p+lo) w) (p+(n-lo-8)) w) p c n (lo+8) (lo+8).
Proof.
  intros seed m p c n lo w NB FIT W L OLD.
  rewrite !fill_block2_merge by exact W. apply byte_fill_pair;[exact NB|exact FIT| |exact OLD].
  apply fill_word2_lanes;assumption.
Qed.
Lemma fill_block4_pair:forall seed m p c n lo w,
  n<=2^32 ->lo+16<=n ->w<2^32 ->word_byte_lanes w c 4 ->byte_fill_state seed m p c n lo lo ->
  byte_fill_state seed (fill_block4 (fill_block4 m (p+lo) w) (p+(n-lo-16)) w) p c n (lo+16) (lo+16).
Proof.
  intros seed m p c n lo w NB FIT W L OLD.
  rewrite !fill_block4_merge by exact W. apply byte_fill_pair;[exact NB|exact FIT| |exact OLD].
  apply fill_word4_lanes;assumption.
Qed.

Lemma fill_scast64_small:forall x,x<2^31 ->scast 32 64 x=x.
Proof.
  intros x X. unfold scast. rewrite (toZ32_small x X),ofZ_N2Z. apply N.mod_small;lia.
Qed.
Lemma fill_delta_bound:forall p,N.land (msub 32 0 p) 15<16.
Proof. intros p. change 15 with (N.ones 4). rewrite N.land_ones. apply N.mod_lt;discriminate. Qed.
Lemma fill_msub_small:forall x y,x<2^32 ->y<=x ->msub 32 x y=x-y.
Proof.
  intros x y X Y. unfold msub. rewrite (N.mod_small y (2^32)) by lia.
  replace (x+(2^32-y)) with ((x-y)+1*2^32) by lia.
  rewrite N.Div0.mod_add. apply N.mod_small;lia.
Qed.
Lemma fill_repeat_count_bound:forall n d,n<2^32 ->(n-d)/4<2^32.
Proof.
  intros n d N. apply N.le_lt_trans with (m:=n-d);[apply N.div_le_upper_bound;lia|lia].
Qed.
Lemma fill_repeat_next_bound:forall n d k,d<=n ->k<(n-d)/4 ->d+4*k+4<=n.
Proof.
  intros n d k D K. pose proof (N.div_mod (n-d) 4 ltac:(discriminate)) as DIV. nia.
Qed.
Lemma fill_repeat_complete:forall n d,d<=n ->n<=d+4*((n-d)/4)+4.
Proof.
  intros n d D. pose proof (N.div_mod (n-d) 4 ltac:(discriminate)) as DIV.
  pose proof (N.mod_lt (n-d) 4 ltac:(discriminate)) as MOD. lia.
Qed.
