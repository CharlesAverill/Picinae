(* Full-width unsigned network decoding and exact big-endian stores. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_bits i386_memory.
From Stdlib Require Import NArith Lia.
Open Scope N.
Lemma network_load32:forall m a,revbytes (getmem 32 LittleE 4 m a) 4=getmem 32 BigE 4 m a.
Proof. intros;symmetry;apply getmem_revbytes;discriminate. Qed.
Lemma network_written_value:forall len m p v,len<=2^32 ->
 getmem 32 BigE len (setmem 32 LittleE len m p (revbytes v len)) p=v mod 2^(len*8).
Proof.
 intros len m p v LEN. rewrite (getmem_revbytes 32 BigE LittleE len) by discriminate.
 rewrite getmem_setmem by exact LEN. rewrite revbytes_mod by lia;rewrite revbytes_involutive;reflexivity.
Qed.
Lemma network_write_frame:forall len m p v,
 memory_region_frame m (setmem 32 LittleE len m p (revbytes v len)) p len.
Proof. intros len m p v a count NO;apply getmem_noverlap;apply noverlap_symmetry;exact NO. Qed.
