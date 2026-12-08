(* Machine segments independent of the earlier trace's callback instructions. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common.
From Stdlib Require Import NArith.
Lemma array_segment_here:forall p Inv xp b t P,
 effinv b p Inv xp t=Some P ->P ->nextinv' p Inv xp b t.
Proof. intros p Inv xp b t P HERE TRUE;apply NIHere';rewrite HERE;exact TRUE. Qed.
Ltac array_segment_invhere:=
 match goal with |- context[Addr ?a]=>eapply array_segment_here;[reflexivity|hnf;psimpl_goal] end.
Ltac array_segment_step:=
 repeat match goal with H:MemAcc _ _ _ _ _ |- _=>clear H end;
 first [eapply NIStep';[reflexivity|reflexivity|];ISA_symbolic_interp;try array_segment_invhere|array_segment_invhere].
