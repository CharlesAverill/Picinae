(* Unsigned network-order reads, independent of host word order. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_bits.
From Stdlib Require Import NArith Lia.
Open Scope N.
Lemma network_load16:forall m a,
  N.lor (N.shiftl (getmem 32 LittleE 1 m a) 8) (N.shiftr (getmem 32 LittleE 2 m a) 8)=
  getmem 32 BigE 2 m a.
Proof.
  intros m a.
  change (N.lor (N.shiftl (getmem 32 LittleE 1 m a) 8)
    (N.shiftr (getmem 32 LittleE 2 m a) (1*8))=getmem 32 BigE (N.succ 1) m a).
  rewrite (shiftr_getmem 32 LittleE 1 2 m a).
  rewrite (getmem_succ 32 BigE 1 m a). unfold cbits.
  rewrite !getmem_1. replace (N.succ a) with (a+1) by lia. reflexivity.
Qed.
