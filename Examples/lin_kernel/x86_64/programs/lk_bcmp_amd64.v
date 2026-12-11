(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: bcmp
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_bcmp_amd64 : program := fun _ a => match a with

(* 0xffffffff81ec5780: JMP 0xffffffff81ec5740 *)
(* 18446744071594334080: JMP 0xffffffff81ec5740 *)
| 0xffffffff81ec5780 => Some (2,
	Jmp (Word 0xffffffff81ec5740 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx lk_bcmp_amd64.
Proof. Picinae_typecheck. Qed.
