(* GrokLanesMem: lane8 of a little-endian multi-byte memory read.
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia Bool.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokLanes.
Open Scope N.

Lemma lane8_0: ∀ k, lane8 0 k = 0.
Proof. intros. unfold lane8. rewrite N.shiftr_0_l. reflexivity. Qed.

Lemma lane8_getmem: ∀ w len m a k,
  lane8 (getmem w LittleE len m a) k = if k <? len then getmem w LittleE 1 m (a + k) else 0.
Proof.
  intros w len. induction len as [|len IH] using N.peano_ind; intros m a k.
  - rewrite getmem_0, lane8_0. destruct (N.ltb_spec k 0); [lia|reflexivity].
  - rewrite getmem_succ. unfold cbits. rewrite lane8_lor, lane8_shiftl by reflexivity.
    assert (GB: getbyte m a w < 256).
    { rewrite <- (getmem_1 w LittleE). apply (getmem_bound w LittleE 1). }
    rewrite (lane8_small (getbyte m a w)) by exact GB. change (8/8) with 1.
    destruct (N.eqb_spec k 0) as [->|K].
    + simpl (1 <=? 0). rewrite N.lor_0_l, N.add_0_r, getmem_1. destruct (N.ltb_spec 0 (N.succ len)); [reflexivity|lia].
    + destruct (N.leb_spec 1 k); [|lia]. rewrite IH, N.lor_0_r.
      destruct (N.ltb_spec (k - 1) len), (N.ltb_spec k (N.succ len)); try lia; try reflexivity.
      f_equal. lia.
Qed.
