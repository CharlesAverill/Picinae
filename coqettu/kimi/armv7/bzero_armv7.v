(* Automatically generated with pcode2coq
arch: armv7
file: ld-musl-armhf.so.1
SHA256: 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
function: bzero
*)

Require Import Picinae_armv7.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition bzero_armv7 : program := fun _ a => match a with

(* 0x0005af8e: mov r2,r1 *)
(*     372622: mov r2,r1 *)
| 0x5af8e => Some (2,
	Move R_R2 (Var R_R1)
)

(* 0x0005af90: movs r1,#0x0 *)
(*     372624: movs r1,#0x0 *)
| 0x5af90 => Some (2,
	Move R_R1 (Word 0x0 32) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R1) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R1) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005af92: b.w 0x0005b4c6 *)
(*     372626: b.w 0x0005b4c6 *)
| 0x5af92 => Some (4,
	Jmp (Word 0x5b4c6 32)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm7typctx bzero_armv7.
Proof. Picinae_typecheck. Qed.
