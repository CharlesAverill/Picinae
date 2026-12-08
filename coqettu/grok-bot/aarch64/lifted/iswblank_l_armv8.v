(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: iswblank_l
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition iswblank_l_armv8 : program := fun _ a => match a with

(* 0x0011ef9c: b 0x0011ef98 *)
(*    1175452: b 0x0011ef98 *)
| 0x11ef9c => Some (4,
	Jmp (Word 0x11ef98 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx iswblank_l_armv8.
Proof. Picinae_typecheck. Qed.
