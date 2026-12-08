From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import armv7_search bsearch_armv7.
Import ARM7Notations.
Open Scope N.

Definition bsearch_entry : addr := 0x5a57c.
Definition bsearch_loop_entry : addr := 0x5a590.
Definition bsearch_comparator_return : addr := 0x5a59e.
Definition bsearch_return : addr := 0x5a5b4.

Definition bsearch_pushmem (s0 : store) : memory :=
  setmem 32 LittleE 4
    (setmem 32 LittleE 4
      (setmem 32 LittleE 4
        (setmem 32 LittleE 4
          (setmem 32 LittleE 4
            (setmem 32 LittleE 4
              (setmem 32 LittleE 4
                (setmem 32 LittleE 4 (s0 V_MEM32) ((s0 R_SP) ⊖ 4) (s0 R_LR))
                ((s0 R_SP) ⊖ 8) (s0 R_R10))
              ((s0 R_SP) ⊖ 12) (s0 R_R9))
            ((s0 R_SP) ⊖ 16) (s0 R_R8))
          ((s0 R_SP) ⊖ 20) (s0 R_R7))
        ((s0 R_SP) ⊖ 24) (s0 R_R6))
      ((s0 R_SP) ⊖ 28) (s0 R_R5))
    ((s0 R_SP) ⊖ 32) (s0 R_R4).

Definition bsearch_frame (s0 s : store) : Prop :=
  s V_MEM32 = bsearch_pushmem s0 /\ s R_SP = (s0 R_SP) ⊖ 32.

Definition bsearch_comparator (s0 : store) : N := (s0 V_MEM32) Ⓓ[s0 R_SP].
Definition bsearch_comparator_entry (s0 : store) : addr :=
  (bsearch_comparator s0) .& 0xfffffffe.

Definition bsearch_same (lt : N -> N -> Prop) (x y : N) : Prop :=
  ~ lt x y /\ ~ lt y x.

Definition bsearch_left (lt : N -> N -> Prop) (key base size off n : N) : Prop :=
  forall j, j < off -> j < n -> lt (search_element base size j) key.

Definition bsearch_right (lt : N -> N -> Prop) (key base size off rem n : N) : Prop :=
  forall j, off + rem <= j -> j < n -> lt key (search_element base size j).

Definition bsearch_sorted (lt : N -> N -> Prop) (base size n : N) : Prop :=
  forall i j, i < j -> j < n ->
    lt (search_element base size i) (search_element base size j).

Definition bsearch_loop (lt : N -> N -> Prop) (s0 s : store) : Prop :=
  exists off rem, off + rem <= s0 R_R2 /\
    s R_R4 = rem /\
    s R_R6 = search_element (s0 R_R1) (s0 R_R3) off /\
    s R_R7 = s0 R_R3 /\ s R_R8 = bsearch_comparator s0 /\
    s R_R9 = s0 R_R0 /\
    bsearch_left lt (s0 R_R0) (s0 R_R1) (s0 R_R3) off (s0 R_R2) /\
    bsearch_right lt (s0 R_R0) (s0 R_R1) (s0 R_R3) off rem (s0 R_R2) /\
    s0 R_R2 < 2^32 /\ bsearch_frame s0 s.

Definition bsearch_comparator_post (lt : N -> N -> Prop) (cs s : store) : Prop :=
  (s R_R0 >> 31 = 1 <-> lt (cs R_R0) (cs R_R1)) /\
  ((s R_R0 >> 31 = 0 /\ s R_R0 <> 0) <-> lt (cs R_R1) (cs R_R0)) /\
  (s R_R0 = 0 <-> bsearch_same lt (cs R_R0) (cs R_R1)) /\
  s V_MEM32 = cs V_MEM32 /\ s R_SP = cs R_SP /\
  s R_R4 = cs R_R4 /\ s R_R5 = cs R_R5 /\ s R_R6 = cs R_R6 /\
  s R_R7 = cs R_R7 /\ s R_R8 = cs R_R8 /\ s R_R9 = cs R_R9 /\
  s R_R10 = cs R_R10.

Definition bsearch_post (lt : N -> N -> Prop) (s0 s : store) : Prop :=
  ((exists k, k < s0 R_R2 /\
      bsearch_same lt (s0 R_R0) (search_element (s0 R_R1) (s0 R_R3) k) /\
      s R_R0 = search_element (s0 R_R1) (s0 R_R3) k) \/
   (s R_R0 = 0 /\
    forall j, j < s0 R_R2 ->
      ~ bsearch_same lt (s0 R_R0) (search_element (s0 R_R1) (s0 R_R3) j))) /\
  bsearch_frame s0 s.

Lemma bsearch_right_shrink lt key base size n off rem mid :
  off + rem <= n -> mid <= rem -> off + mid < n ->
  bsearch_right lt key base size off rem n ->
  bsearch_sorted lt base size n ->
  (forall x y z, lt x y -> lt y z -> lt x z) ->
  lt key (search_element base size (off + mid)) ->
  bsearch_right lt key base size off mid n.
Proof.
  intros BOUND MB MID RIGHT SORT TRANS HKEY j HJ HJN.
  destruct (N.eq_dec j (off + mid)) as [EQ|NE].
  - subst j. exact HKEY.
  - destruct (N.le_gt_cases (off + rem) j) as [OLD|NEW].
    + apply RIGHT; assumption.
    + apply TRANS with (y := search_element base size (off + mid)).
      * exact HKEY.
      * apply SORT; lia.
Qed.

Lemma bsearch_left_grow lt key base size n off rem mid :
  off + rem <= n -> mid < rem ->
  bsearch_left lt key base size off n ->
  bsearch_sorted lt base size n ->
  (forall x y z, lt x y -> lt y z -> lt x z) ->
  lt (search_element base size (off + mid)) key ->
  bsearch_left lt key base size (off + mid + 1) n.
Proof.
  intros BOUND MB LEFT SORT TRANS HKEY j HJ HJN.
  destruct (N.eq_dec j (off + mid)) as [EQ|NE].
  - subst j. exact HKEY.
  - destruct (N.lt_ge_cases j off) as [OLD|NEW].
    + apply LEFT; assumption.
    + apply TRANS with (y := search_element base size (off + mid)).
      * apply SORT; lia.
      * exact HKEY.
Qed.

Lemma bsearch_no_same_bounds lt key base size n off rem :
  bsearch_left lt key base size off n ->
  bsearch_right lt key base size off rem n ->
  rem = 0 ->
  forall j, j < n -> ~ bsearch_same lt key (search_element base size j).
Proof.
  intros LEFT RIGHT REM j HJN [HF HB].
  destruct (N.lt_ge_cases j off) as [HL|HR].
  - exact (HB (LEFT j HL HJN)).
  - assert (HR' : off + rem <= j) by lia.
    exact (HF (RIGHT j HR' HJN)).
Qed.

Lemma bsearch_remaining rem mid :
  mid < rem -> rem < 2^32 -> (rem ⊖ 1) ⊖ mid = rem - (mid + 1).
Proof.
  intros MB RB. rewrite (msub_sub 32 rem 1) by lia.
  rewrite (N.mod_small (rem-1) (2^32)) by lia.
  rewrite (msub_sub 32 (rem-1) mid) by lia.
  rewrite (N.mod_small (rem-1-mid) (2^32)) by lia. lia.
Qed.

Definition bsearch_family (cmp : addr) (lt : N -> N -> Prop)
    (cs ps : store) : invariant_set :=
  fun T Inv Post NoInv s a =>
  if a =? bsearch_entry then Inv 1 (s = ps)
  else if a =? bsearch_loop_entry then Inv 1 (bsearch_loop lt ps s)
  else if a =? bsearch_return then Post 1 (bsearch_post lt ps s)
  else if a =? bsearch_comparator_return then Post 0 (bsearch_comparator_post lt cs s)
  else if a =? cmp then Inv 0 (s = cs)
  else NoInv.
