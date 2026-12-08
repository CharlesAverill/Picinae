From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  memcpy_armv7 memcpy_family memcpy_mod_window memcpy_done_window memcpy_prefix.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Definition memcpy_tail_address : addr := 0x5af56.

Definition memcpy_invs (cs : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      if a =? memcpy_tail_address then Some (memcpy_tail cs s)
      else if a =? memcpy_prefix_address then Some (memcpy_prefix cs s)
      else if a =? memcpy_aligned_loop_address then Some (memcpy_aligned_loop cs s)
      else if a =? memcpy_aligned_remainder_address then Some (memcpy_aligned_remainder cs s)
      else if a =? memcpy_aligned_stage16_address then Some (memcpy_aligned_mod_window 8 cs s)
      else if a =? memcpy_aligned_stage2_address then Some (memcpy_aligned_mod_window 2 cs s)
      else if a =? memcpy_aligned_done_address then Some (memcpy_aligned_done_window cs s)
      else if (a =? memcpy_return) || (a =? memcpy_aligned_return)
      then Some (memcpy_post cs s)
      else None
  | _ => None
  end.

Definition memcpy_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => (a =? memcpy_return) || (a =? memcpy_aligned_return)
  | _ => false
  end.

Theorem memcpy_nwc : forall s1 s2, memcpy_armv7 s1 = memcpy_armv7 s2.
Proof. reflexivity. Qed.

Theorem memcpy_welltyped : welltyped_prog arm7typctx memcpy_armv7.
Proof. exact welltyped. Qed.

Lemma memcpy_tail_next cs s t :
  models arm7typctx cs ->
  memcpy_valid cs ->
  memcpy_tail cs s ->
  nextinv memcpy_armv7 (memcpy_invs cs) memcpy_exit false
    ((Addr memcpy_tail_address, s) :: t).
Proof.
  intros MDL VALID PRE.
  unfold memcpy_tail, memcpy_outer_frame, memcpy_outer_saved in PRE.
  destruct PRE as (k & KN & REM & R0 & R1 & R2 & SRC & COPY &
    (SP & O0 & O4 & OLR) & R5 & R6 & R7 & R8 & R9 & R10 & R11).
  assert (CASES : cs R_R2 - k = 0 \/ cs R_R2 - k = 1 \/
    cs R_R2 - k = 2 \/ cs R_R2 - k = 3) by lia.
  destruct VALID as (DN & SN & SPL & SPH & NO & NOD & NOS).
  destruct CASES as [E|[E|[E|E]]]; do 1 arm7_step; rewrite E; do 12 arm7_step.
  all: elimstore; psimpl.
  - split.
    + intros i HI. apply COPY. lia.
    + repeat split; try assumption; try reflexivity.
  - lazymatch goal with
    | [ SRC : memcpy_source ?m0 ?m ?src ?n,
        COPY : memcpy_copied ?m0 ?m ?dst ?src ?kk,
        DN : ?dst + ?n <= 2^32,
        NO : ~ overlap 32 ?dst ?n ?src ?n,
        SPL : 40 <= ?sp, SPH : ?sp < 2^32,
        NOD : ~ overlap 32 ?dst ?n (?sp ⊖ 40) 40 |- _ ] =>
        assert (KN1 : kk+1 <= n) by lia;
        pose proof (memcpy_copy_word m0 m dst src n kk 1 NO DN KN1 SRC COPY)
          as [SRC1 COPY1];
        pose proof (memcpy_outer_saved_store_raw sp dst n kk 1
          (m Ⓑ[src+kk]) m _ _ _ SPL SPH NOD KN1 O0 O4 OLR) as SAVE1;
        destruct SAVE1 as (S0 & S4 & SLR);
        split;
        [ intros i HI; apply COPY1; lia
        | repeat split; try assumption; try reflexivity ]
    end.
  - lazymatch goal with
    | [ SRC : memcpy_source ?m0 ?m ?src ?n,
        COPY : memcpy_copied ?m0 ?m ?dst ?src ?kk,
        DN : ?dst + ?n <= 2^32,
        NO : ~ overlap 32 ?dst ?n ?src ?n,
        SPL : 40 <= ?sp, SPH : ?sp < 2^32,
        NOD : ~ overlap 32 ?dst ?n (?sp ⊖ 40) 40 |- _ ] =>
        assert (KN1 : kk+1 <= n) by lia;
        assert (KN2 : kk+1+1 <= n) by lia;
        pose proof (memcpy_copy_word m0 m dst src n kk 1 NO DN KN1 SRC COPY)
          as [SRC1 COPY1];
        pose proof (memcpy_outer_saved_store_raw sp dst n kk 1
          (m Ⓑ[src+kk]) m _ _ _ SPL SPH NOD KN1 O0 O4 OLR) as SAVE1;
        destruct SAVE1 as (S0 & S4 & SLR);
        set (m1 := setmem 32 LittleE 1 m (dst+kk) (m Ⓑ[src+kk]));
        assert (EQ1 : m1 Ⓑ[src+(kk+1)] = m Ⓑ[src+(kk+1)]);
        [ unfold m1; etransitivity;
          [ apply getmem_index_unchanged with (len := n); [exact SRC1|lia]
          | symmetry; apply getmem_index_unchanged with (len := n); [exact SRC|lia] ]
        | ];
        pose proof (memcpy_copy_word m0 m1 dst src n (kk+1) 1 NO DN KN2 SRC1 COPY1)
          as [SRC2 COPY2];
        pose proof (memcpy_outer_saved_store_raw sp dst n (kk+1) 1
          (m1 Ⓑ[src+(kk+1)]) m1 _ _ _ SPL SPH NOD KN2 S0 S4 SLR) as SAVE2;
        set (m2 := setmem 32 LittleE 1 m1 (dst+(kk+1)) (m1 Ⓑ[src+(kk+1)]));
        replace (1+dst+kk) with (dst+(kk+1)) by lia;
        replace (1+src+kk) with (src+(kk+1)) by lia;
        rewrite <- EQ1; fold m1; fold m2;
        destruct SAVE2 as (T0 & T4 & TLR);
        split;
        [ intros i HI; apply COPY2; lia
        | repeat split; try assumption; try reflexivity ]
    end.
  - lazymatch goal with
    | [ SRC : memcpy_source ?m0 ?m ?src ?n,
        COPY : memcpy_copied ?m0 ?m ?dst ?src ?kk,
        DN : ?dst + ?n <= 2^32,
        NO : ~ overlap 32 ?dst ?n ?src ?n,
        SPL : 40 <= ?sp, SPH : ?sp < 2^32,
        NOD : ~ overlap 32 ?dst ?n (?sp ⊖ 40) 40 |- _ ] =>
        assert (KN1 : kk+1 <= n) by lia;
        assert (KN2 : kk+1+1 <= n) by lia;
        assert (KN3 : kk+1+1+1 <= n) by lia;
        pose proof (memcpy_copy_word m0 m dst src n kk 1 NO DN KN1 SRC COPY)
          as [SRC1 COPY1];
        pose proof (memcpy_outer_saved_store_raw sp dst n kk 1
          (m Ⓑ[src+kk]) m _ _ _ SPL SPH NOD KN1 O0 O4 OLR) as SAVE1;
        destruct SAVE1 as (S0 & S4 & SLR);
        set (m1 := setmem 32 LittleE 1 m (dst+kk) (m Ⓑ[src+kk]));
        assert (EQ1 : m1 Ⓑ[src+(kk+1)] = m Ⓑ[src+(kk+1)]);
        [ unfold m1; etransitivity;
          [ apply getmem_index_unchanged with (len := n); [exact SRC1|lia]
          | symmetry; apply getmem_index_unchanged with (len := n); [exact SRC|lia] ]
        | ];
        pose proof (memcpy_copy_word m0 m1 dst src n (kk+1) 1 NO DN KN2 SRC1 COPY1)
          as [SRC2 COPY2];
        pose proof (memcpy_outer_saved_store_raw sp dst n (kk+1) 1
          (m1 Ⓑ[src+(kk+1)]) m1 _ _ _ SPL SPH NOD KN2 S0 S4 SLR) as SAVE2;
        destruct SAVE2 as (T0 & T4 & TLR);
        set (m2 := setmem 32 LittleE 1 m1 (dst+(kk+1)) (m1 Ⓑ[src+(kk+1)]));
        assert (EQ2 : m2 Ⓑ[src+(kk+1+1)] = m Ⓑ[src+(kk+1+1)]);
        [ unfold m2; etransitivity;
          [ apply getmem_index_unchanged with (len := n); [exact SRC2|lia]
          | symmetry; apply getmem_index_unchanged with (len := n); [exact SRC|lia] ]
        | ];
        pose proof (memcpy_copy_word m0 m2 dst src n (kk+1+1) 1 NO DN KN3 SRC2 COPY2)
          as [SRC3 COPY3];
        pose proof (memcpy_outer_saved_store_raw sp dst n (kk+1+1) 1
          (m2 Ⓑ[src+(kk+1+1)]) m2 _ _ _ SPL SPH NOD KN3 T0 T4 TLR) as SAVE3;
        set (m3 := setmem 32 LittleE 1 m2 (dst+(kk+1+1))
          (m2 Ⓑ[src+(kk+1+1)]));
        replace (1+dst+kk) with (dst+(kk+1)) by lia;
        replace (1+src+kk) with (src+(kk+1)) by lia;
        replace (2+dst+kk) with (dst+(kk+1+1)) by lia;
        replace (2+src+kk) with (src+(kk+1+1)) by lia;
        rewrite <- EQ1, <- EQ2; fold m1; fold m2; fold m3;
        destruct SAVE3 as (U0 & U4 & ULR);
        split;
        [ intros i HI; apply COPY3; lia
        | repeat split; try assumption; try reflexivity ]
    end.
Qed.

