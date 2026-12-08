(* Automatically generated with pcode2coq
arch: armv7
file: ld-musl-armhf.so.1
SHA256: 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
function: strcasecmp_l
*)

Require Import Picinae_armv7.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strcasecmp_l_armv7 : program := fun _ a => match a with

(* 0x0005b69c: b.w 0x0005b662 *)
(*     374428: b.w 0x0005b662 *)
| 0x5b69c => Some (4,
	Jmp (Word 0x5b662 32)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm7typctx strcasecmp_l_armv7.
Proof. Picinae_typecheck. Qed.
