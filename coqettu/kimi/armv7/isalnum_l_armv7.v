(* Automatically generated with pcode2coq
arch: armv7
file: ld-musl-armhf.so.1
SHA256: 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
function: isalnum_l
*)

Require Import Picinae_armv7.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition isalnum_l_armv7 : program := fun _ a => match a with

(* 0x0004d950: b.w 0x0004d936 *)
(*     317776: b.w 0x0004d936 *)
| 0x4d950 => Some (4,
	Jmp (Word 0x4d936 32)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm7typctx isalnum_l_armv7.
Proof. Picinae_typecheck. Qed.
