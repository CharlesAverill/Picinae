(* Automatically generated with pcode2coq
arch: armv7
file: ld-musl-armhf.so.1
SHA256: 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
function: bcmp
*)

Require Import Picinae_armv7.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition bcmp_armv7 : program := fun _ a => match a with

(* 0x0005af80: b.w 0x0005b0b2 *)
(*     372608: b.w 0x0005b0b2 *)
| 0x5af80 => Some (4,
	Jmp (Word 0x5b0b2 32)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm7typctx bcmp_armv7.
Proof. Picinae_typecheck. Qed.
