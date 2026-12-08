(* Destination prefix cannot affect unread source on a forward-safe copy.
   This is the modular direction test used by the actual memmove tail branch. *)
Require Import Picinae_i386.
From Stdlib Require Import NArith Lia.
Open Scope N.
Lemma copy_once_wrap:forall delta u,delta<2^32 ->u<2^32 ->2^32<=delta+u ->
 (delta+u)mod 2^32=delta+u-2^32.
Proof.
 intros delta u D U WRAP.
 replace(delta+u)with((delta+u-2^32)+1*2^32)at 1 by(clear - WRAP;lia).
 rewrite N.Div0.mod_add;apply N.mod_small;clear - D U;lia.
Qed.
Lemma copy_forward_prefix_separated:forall p q n k len,
 n<2^32 ->n<=msub 32 p q ->k+len<=n ->~overlap 32 p k(q+k)len.
Proof.
 intros p q n k len NB SAFE FIT(u & v & U & V & EQ).
 pose proof(msub_lt 32 p q)as DELTAB.
 pose proof(f_equal(fun a=>msub 32 a q)EQ)as DIFF.
 cbn beta in DIFF;rewrite !msub_mod_l,add_msub_swap in DIFF by reflexivity.
 replace(q+k+v)with(q+(k+v))in DIFF by(clear;lia).
 rewrite add_msub_l in DIFF;rewrite(N.mod_small(k+v)(2^32))in DIFF by(clear - NB FIT V;lia).
 destruct(N.lt_ge_cases(msub 32 p q+u)(2^32))as[SMALL|LARGE].
 - rewrite N.mod_small in DIFF by exact SMALL;clear - SAFE FIT U V DIFF;lia.
 - rewrite copy_once_wrap in DIFF by(first[exact DELTAB|clear - NB FIT U LARGE;lia]).
   clear - DELTAB U DIFF;lia.
Qed.
