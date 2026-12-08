(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: bcopy
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition bcopy_armv8 : program := fun _ a => match a with

(* 0x0015e0ec: mov x3,x0 *)
(*    1433836: mov x3,x0 *)
| 0x15e0ec => Some (4,
	Move R_X3 (Var R_X0)
)

(* 0x0015e0f0: mov x0,x1 *)
(*    1433840: mov x0,x1 *)
| 0x15e0f0 => Some (4,
	Move R_X0 (Var R_X1)
)

(* 0x0015e0f4: mov x1,x3 *)
(*    1433844: mov x1,x3 *)
| 0x15e0f4 => Some (4,
	Move R_X1 (Var R_X3)
)

(* 0x0015e0f8: b 0x0015e708 *)
(*    1433848: b 0x0015e708 *)
| 0x15e0f8 => Some (4,
	Jmp (Word 0x15e708 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx bcopy_armv8.
Proof. Picinae_typecheck. Qed.
