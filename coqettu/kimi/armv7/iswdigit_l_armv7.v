(* Automatically generated with pcode2coq
arch: armv7
file: ld-musl-armhf.so.1
SHA256: 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
function: iswdigit_l
*)

Require Import Picinae_armv7.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition iswdigit_l_armv7 : program := fun _ a => match a with

(* 0x0004dadc: b.w 0x0004dad0 *)
(*     318172: b.w 0x0004dad0 *)
| 0x4dadc => Some (4,
	Jmp (Word 0x4dad0 32)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm7typctx iswdigit_l_armv7.
Proof. Picinae_typecheck. Qed.
