(* Frozen-source copying in descending byte order, including overlapping buffers. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_memory i386_byte_copy.
From Stdlib Require Import NArith Lia.
Open Scope N.
Definition reverse_copy_bytes(source:memory)(q p n j:N)(seed:memory):memory:=
 N.recursion seed(fun i acc=>setmem 32 LittleE 1 acc(p+(n-(i+1)))(getmem 32 LittleE 1 source(q+(n-(i+1)))))j.
Lemma reverse_copy_succ:forall source q p n j seed,reverse_copy_bytes source q p n(j+1)seed=
 setmem 32 LittleE 1(reverse_copy_bytes source q p n j seed)(p+(n-(j+1)))(getmem 32 LittleE 1 source(q+(n-(j+1)))).
Proof.
 intros;replace(j+1)with(N.succ j)by(clear;lia);unfold reverse_copy_bytes.
 rewrite N.recursion_succ by(repeat(hnf;intros);subst;reflexivity);rewrite !N.add_1_r;reflexivity.
Qed.
Lemma reverse_copy_tail_frame:forall source q p n j seed,j<=n ->
 memory_region_frame seed(reverse_copy_bytes source q p n j seed)(p+(n-j))j.
Proof.
 intros source q p n j;induction j using N.peano_ind;intros seed J a count NO;[reflexivity|].
 replace(N.succ j)with(j+1)in * by(clear;lia);rewrite reverse_copy_succ,getmem_noverlap.
 - apply IHj;[clear - J;lia|].
   eapply noverlap_shrink with(a1:=p+(n-(j+1)))(len1:=j+1);[|exact NO].
   replace(p+(n-j))with((p+(n-(j+1)))+1)by(clear - J;lia).
   rewrite add_msub_l;change(1+j<=j+1);clear;lia.
 - apply noverlap_symmetry;eapply noverlap_shrink with(a1:=p+(n-(j+1)))(len1:=j+1);[rewrite msub_diag;clear;lia|exact NO].
Qed.
Lemma reverse_copy_suffix:forall source q p n j seed,n<=2^32 ->j<=n ->forall i,n-j<=i ->i<n ->
 getmem 32 LittleE 1(reverse_copy_bytes source q p n j seed)(p+i)=getmem 32 LittleE 1 source(q+i).
Proof.
 intros source q p n j;induction j using N.peano_ind;intros seed NB J i LOW I;[clear - LOW I;lia|].
 replace(N.succ j)with(j+1)in * by(clear;lia);rewrite reverse_copy_succ.
 destruct(N.eq_dec i(n-(j+1)))as[EQ|NE].
 - rewrite EQ,getmem_setmem by(clear;lia);apply N.mod_small;apply getmem_bound.
 - rewrite getmem_noverlap.
   + apply IHj;first[exact NB|clear - J LOW NE I;lia].
   + apply distinct_byte_cells with(n:=n);clear - NB J I NE;lia.
Qed.
Lemma reverse_copy_result:forall source q p n seed,n<=2^32 ->forall i,i<n ->
 getmem 32 LittleE 1(reverse_copy_bytes source q p n n seed)(p+i)=getmem 32 LittleE 1 source(q+i).
Proof. intros;apply reverse_copy_suffix;first[assumption|clear;lia]. Qed.
Lemma reverse_unread_separated:forall p q n j,q<=p ->p+n<=2^32 ->j<n ->
 ~overlap 32(p+(n-j))j(q+(n-(j+1)))1.
Proof.
 intros p q n j QP PN J(u & v & U & V & EQ);assert(v=0)by(clear - V;lia);subst v;rewrite N.add_0_r in EQ.
 rewrite !N.mod_small in EQ by(clear - QP PN J U;lia);clear - QP J U EQ;lia.
Qed.
Lemma reverse_copy_unread:forall source q p n j seed,q<=p ->p+n<=2^32 ->j<n ->
 getmem 32 LittleE 1(reverse_copy_bytes source q p n j seed)(q+(n-(j+1)))=getmem 32 LittleE 1 seed(q+(n-(j+1))).
Proof.
 intros source q p n j seed QP PN J;apply reverse_copy_tail_frame;[clear - J;lia|apply reverse_unread_separated;assumption].
Qed.
