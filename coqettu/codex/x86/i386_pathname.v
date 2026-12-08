(* Original slash suffixes, in-place basename trimming and backwards components. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_memory i386_byte_copy.
From Stdlib Require Import NArith Lia.
Open Scope N.
Definition path_dot:N:=0xb311a.
Definition path_slash:N:=0xb36a2.
Definition path_slash_suffix orig p n r:=forall j,r<=j<n ->getmem 32 LittleE 1 orig (p+j)=47.
Definition path_trimmed seed m p n r:=memory_region_frame seed m (p+r) (n-r) /\
 (forall j,r<=j<n ->getmem 32 LittleE 1 m (p+j)=0).
Definition path_component orig p r b:=b<r /\(b=0 \/getmem 32 LittleE 1 orig (p+(b-1))=47) /\
 ((r=1 /\getmem 32 LittleE 1 orig p=47) \/(forall j,b<=j<r ->getmem 32 LittleE 1 orig (p+j)<>47)).
Definition path_component_scanned orig p r b:=
 (r=1 /\getmem 32 LittleE 1 orig p=47) \/(forall j,b<=j<r ->getmem 32 LittleE 1 orig (p+j)<>47).
Lemma path_trimmed_initial:forall seed p n,path_trimmed seed seed p n n.
Proof. intros;split;[intros a w NO;reflexivity|intros j J;clear - J;lia]. Qed.
Lemma path_slash_suffix_initial:forall orig p n,path_slash_suffix orig p n n.
Proof. intros orig p n j J;clear - J;lia. Qed.
Lemma path_slash_suffix_advance:forall orig p n r,0<r ->path_slash_suffix orig p n r ->
 getmem 32 LittleE 1 orig (p+(r-1))=47 ->path_slash_suffix orig p n (r-1).
Proof.
 intros orig p n r R SUFFIX SLASH j J;destruct (N.lt_ge_cases j r) as [LT|GE].
 - replace j with (r-1) by (clear - R LT J;lia);exact SLASH.
 - apply SUFFIX;clear - J GE;lia.
Qed.
Lemma path_trimmed_advance:forall seed m p n r,n<2^32 ->0<r<=n ->path_trimmed seed m p n r ->
 path_trimmed seed (setmem 32 LittleE 1 m (p+(r-1)) 0) p n (r-1).
Proof.
 intros seed m p n r BOUND R [FRAME ZERO];split.
 - intros a w NO;rewrite getmem_noverlap.
   + apply FRAME.
     assert (NO':~overlap 32 ((p+(r-1))+1) (n-r) a w).
     { apply (noverlap_index_l 32 _ _ _ _ 1 (n-r) NO);clear - R;lia. }
     replace (p+(r-1)+1) with (p+r) in NO' by (clear - R;lia);exact NO'.
   + apply noverlap_symmetry;pose proof (noverlap_index_l 32 _ _ _ _ 0 1 NO ltac:(clear - R;lia)) as BYTE.
     rewrite N.add_0_r in BYTE;exact BYTE.
 - intros j J;destruct (N.eq_dec j (r-1)) as [EQ|NE].
   + subst j;rewrite getmem_setmem by (clear;lia);reflexivity.
   + rewrite getmem_noverlap.
     * apply ZERO;clear - R J NE;lia.
     * apply noverlap_symmetry;apply (distinct_byte_cells p n (r-1) j);clear - BOUND R J NE;lia.
Qed.
Lemma path_trimmed_prefix:forall seed m p n r j,n<2^32 ->r<=n ->j<r ->path_trimmed seed m p n r ->
 getmem 32 LittleE 1 m (p+j)=getmem 32 LittleE 1 seed (p+j).
Proof.
 intros seed m p n r j BOUND R J [FRAME ZERO];apply FRAME;intros (u & v & U & V & EQ).
 assert (v=0) by (clear - V;lia);subst v;rewrite N.add_0_r in EQ.
 replace (p+r+u) with (p+(r+u)) in EQ by (clear;lia).
 apply (f_equal (fun a=>msub 32 a p)) in EQ;cbn beta in EQ.
 rewrite !msub_mod_l,!add_msub_l in EQ by reflexivity;rewrite !N.mod_small in EQ by (clear - BOUND R J U;lia);clear - EQ R J U;lia.
Qed.
Lemma path_trimmed_terminator:forall seed m p n r,n<2^32 ->r<=n ->
 getmem 32 LittleE 1 seed (p+n)=0 ->path_trimmed seed m p n r ->getmem 32 LittleE 1 m (p+r)=0.
Proof.
 intros seed m p n r BOUND R END [FRAME ZERO];destruct (N.eq_dec r n) as [EQ|NE].
 - subst r;rewrite FRAME;[exact END|rewrite N.sub_diag;apply overlap_0_l].
 - apply ZERO;clear - R NE;lia.
Qed.
Lemma path_component_scan_initial:forall orig p r,0<r ->
 (r=1 \/getmem 32 LittleE 1 orig (p+(r-1))<>47) ->path_component_scanned orig p r (r-1).
Proof.
 intros orig p r R STOP;destruct STOP as [ONE|NZ].
 - subst r;destruct (N.eq_dec (getmem 32 LittleE 1 orig p) 47) as [YES|NO].
   + left;exact (conj eq_refl YES).
   + right;intros j J;replace j with 0 by (clear - J;lia);rewrite N.add_0_r;exact NO.
 - right;intros j J;replace j with (r-1) by (clear - R J;lia);exact NZ.
Qed.
Lemma path_component_scan_advance:forall orig p r b,0<b ->b<r ->path_component_scanned orig p r b ->
 getmem 32 LittleE 1 orig (p+(b-1))<>47 ->path_component_scanned orig p r (b-1).
Proof.
 intros orig p r b B FIT [[ONE SLASH]|SCAN] NZ;[clear - B FIT ONE;lia|right].
 intros j J;destruct (N.lt_ge_cases j b) as [LT|GE].
 - replace j with (b-1) by (clear - B LT J;lia);exact NZ.
 - apply SCAN;clear - J GE;lia.
Qed.
Lemma path_component_scan_stop:forall orig p r b,b<r ->path_component_scanned orig p r b ->
 (b=0 \/getmem 32 LittleE 1 orig (p+(b-1))=47) ->path_component orig p r b.
Proof. intros;exact (conj H (conj H1 H0)). Qed.
