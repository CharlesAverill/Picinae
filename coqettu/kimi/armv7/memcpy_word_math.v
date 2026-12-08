From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
Import ARM7Notations.
Open Scope N.

Lemma memcpy_getmem32_from16 m a :
  getmem 32 LittleE 4 m a =
    N.lor (getmem 32 LittleE 2 m a)
      (N.shiftl (getmem 32 LittleE 2 m (a+2)) 16).
Proof.
  change (getmem 32 LittleE (2+2) m a =
    N.lor (getmem 32 LittleE 2 m a)
      (N.shiftl (getmem 32 LittleE 2 m (a+2)) 16)).
  rewrite getmem_split. unfold cbits. apply N.lor_comm.
Qed.

Lemma memcpy_getmem32_from8 m a :
  getmem 32 LittleE 4 m a =
    N.lor (getmem 32 LittleE 1 m a)
      (N.shiftl (getmem 32 LittleE 3 m (a+1)) 8).
Proof.
  change (getmem 32 LittleE (1+3) m a =
    N.lor (getmem 32 LittleE 1 m a)
      (N.shiftl (getmem 32 LittleE 3 m (a+1)) 8)).
  rewrite getmem_split. unfold cbits. apply N.lor_comm.
Qed.

Lemma memcpy_getmem32_from24 m a :
  getmem 32 LittleE 4 m a =
    N.lor (getmem 32 LittleE 3 m a)
      (N.shiftl (getmem 32 LittleE 1 m (a+3)) 24).
Proof.
  change (getmem 32 LittleE (3+1) m a =
    N.lor (getmem 32 LittleE 3 m a)
      (N.shiftl (getmem 32 LittleE 1 m (a+3)) 24)).
  rewrite getmem_split. unfold cbits. apply N.lor_comm.
Qed.

Lemma memcpy_getmem16_from8 m a :
  getmem 32 LittleE 2 m a =
    N.lor (getmem 32 LittleE 1 m a)
      (N.shiftl (getmem 32 LittleE 1 m (a+1)) 8).
Proof.
  change (getmem 32 LittleE (1+1) m a =
    N.lor (getmem 32 LittleE 1 m a)
      (N.shiftl (getmem 32 LittleE 1 m (a+1)) 8)).
  rewrite getmem_split. unfold cbits. apply N.lor_comm.
Qed.
