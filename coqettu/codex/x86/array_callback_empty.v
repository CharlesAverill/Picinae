(* Empty arrays need no callable comparator: no index satisfies the call pre. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls.
From Picinae.coqettu.codex.x86 Require Import i386_array_callback.
From Stdlib Require Import NArith Lia.
Definition array_comparator_empty caller entry key element Data Protected order:
 array_comparator caller entry key element 0 Data Protected order.
Proof.
 refine {|comparator_code:=fun _ _=>None;
  comparator_invs:=fun _ _ _=>None;
  comparator_exit:=fun _ _ _=>false|}.
 - intros s a;exact I.
 - intros a s NO;contradiction.
 - intros i sc t NO;split;reflexivity.
 - intros;reflexivity.
 - intros;reflexivity.
 - intros i sc PRE;destruct PRE as [LT REST];clear - LT;lia.
 - intros i sc PRE;destruct PRE as [LT REST];clear - LT;lia.
 - intros i sc a sr tl PRE;destruct PRE as [LT REST];clear - LT;lia.
Defined.
