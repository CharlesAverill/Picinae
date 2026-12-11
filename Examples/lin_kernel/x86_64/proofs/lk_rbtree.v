(* Shared definitions for the rbtree (lib/rbtree.c) proofs.
   struct rb_node { unsigned long __rb_parent_color; struct rb_node *rb_right, *rb_left; }
   at offsets 0, 8, 16; the parent pointer is __rb_parent_color with the low 2 (colour) bits cleared. *)
Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith.
Open Scope N.

Definition rb_pc (m:memory) n := m Ⓠ[n].
Definition rb_right (m:memory) n := m Ⓠ[8 + n].
Definition rb_left (m:memory) n := m Ⓠ[16 + n].
Definition rb_parent (m:memory) n := N.land (m Ⓠ[n]) 18446744073709551612.

(* rb_left_deepest_node: descend left when possible, else right, until a leaf *)
Inductive deepest (m:memory) : N -> N -> Prop :=
| dp_left: forall n r, rb_left m n <> 0 -> deepest m (rb_left m n) r -> deepest m n r
| dp_right: forall n r, rb_left m n = 0 -> rb_right m n <> 0 -> deepest m (rb_right m n) r -> deepest m n r
| dp_leaf: forall n, rb_left m n = 0 -> rb_right m n = 0 -> deepest m n n.

(* follow rb_left (resp. rb_right) links from n until a node with none *)
Inductive leftmost (m:memory) : N -> N -> Prop :=
| lm_step: forall n r, rb_left m n <> 0 -> leftmost m (rb_left m n) r -> leftmost m n r
| lm_stop: forall n, rb_left m n = 0 -> leftmost m n n.
Inductive rightmost (m:memory) : N -> N -> Prop :=
| rm_step: forall n r, rb_right m n <> 0 -> rightmost m (rb_right m n) r -> rightmost m n r
| rm_stop: forall n, rb_right m n = 0 -> rightmost m n n.

(* climb while n is the right (resp. left) child of its parent; the result is the first ancestor
   reached from a left (resp. right) child, or 0 *)
Inductive up_right (m:memory) : N -> N -> Prop :=
| ur_step: forall n r, rb_parent m n <> 0 -> rb_right m (rb_parent m n) = n -> up_right m (rb_parent m n) r -> up_right m n r
| ur_stop: forall n, rb_parent m n = 0 \/ rb_right m (rb_parent m n) <> n -> up_right m n (rb_parent m n).
Inductive up_left (m:memory) : N -> N -> Prop :=
| ul_step: forall n r, rb_parent m n <> 0 -> rb_left m (rb_parent m n) = n -> up_left m (rb_parent m n) r -> up_left m n r
| ul_stop: forall n, rb_parent m n = 0 \/ rb_left m (rb_parent m n) <> n -> up_left m n (rb_parent m n).
