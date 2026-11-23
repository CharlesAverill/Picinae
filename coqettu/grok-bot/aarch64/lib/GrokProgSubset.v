(* GrokProgSubset: program-subset (prog_subset) facts used to compose the
   lifted programs of callers and callees with updateall2.

   Picinae states program inclusion pointwise over the store,
     prog_subset p1 p2  :=  forall s, p1 s ⊆ p2 s,
   so each fact below is the corresponding pfsub (⊆) lemma of
   Picinae_theory applied at every store.

   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)

Require Import Picinae_theory.
From Stdlib Require Import FunctionalExtensionality.

Theorem prog_subset_refl {A B C}:
  forall (p: A -> B -> option C), prog_subset p p.
Proof. intros p s. apply pfsub_refl. Qed.

Theorem prog_subset_trans {A B C}:
  forall (p1 p2 p3: A -> B -> option C),
  prog_subset p1 p2 -> prog_subset p2 p3 -> prog_subset p1 p3.
Proof. intros p1 p2 p3 H12 H23 s. exact (pfsub_trans _ _ _ (H12 s) (H23 s)). Qed.

(* The base program is contained in any overlay of it (cf. subset_updateall). *)
Theorem prog_subset_updateall2 {A B C}:
  forall (f g: A -> B -> option C), prog_subset f (updateall2 g f).
Proof. intros f g s. apply subset_updateall. Qed.

(* Overlaying a program with one of its subsets changes nothing
   (cf. updateall_subset). *)
Theorem updateall2_prog_subset {A B C}:
  forall (f g: A -> B -> option C), prog_subset f g -> updateall2 g f = g.
Proof.
  intros f g SS. apply functional_extensionality. intro s.
  unfold updateall2. apply updateall_subset, SS.
Qed.

(* Overlays are monotone in the underlying program (cf. updateall_mono). *)
Theorem updateall2_prog_mono {A B C}:
  forall (f1 f2 g: A -> B -> option C), prog_subset f1 f2 ->
  prog_subset (updateall2 f1 g) (updateall2 f2 g).
Proof. intros f1 f2 g SS s. unfold updateall2. apply updateall_mono, SS. Qed.
