(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: iswalpha_l
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition iswalpha_l_amd64 : program := fun _ a => match a with

(* 0x001416f9: JMP 0x001416b7 *)
(*    1316601: JMP 0x001416b7 *)
| 0x1416f9 => Some (5,
	Jmp (Word 0x1416b7 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx iswalpha_l_amd64.
Proof. Picinae_typecheck. Qed.
