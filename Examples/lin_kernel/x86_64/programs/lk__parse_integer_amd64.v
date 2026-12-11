(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: _parse_integer
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk__parse_integer_amd64 : program := fun _ a => match a with

(* 0xffffffff81626e00: MOV ECX,0x7fffffff *)
(* 18446744071585295872: MOV ECX,0x7fffffff *)
| 0xffffffff81626e00 => Some (5,
	Move R_RCX (Word 0x7fffffff 64)
)

(* 0xffffffff81626e05: JMP 0xffffffff81626d70 *)
(* 18446744071585295877: JMP 0xffffffff81626d70 *)
| 0xffffffff81626e05 => Some (5,
	Jmp (Word 0xffffffff81626d70 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx lk__parse_integer_amd64.
Proof. Picinae_typecheck. Qed.
