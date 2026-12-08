(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: ffsl
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition ffsl_amd64 : program := fun _ a => match a with

(* 0x001b8720: ENDBR64 *)
(*    1804064: ENDBR64 *)
| 0x1b8720 => Some (4,
	Nop
)

(* 0x001b8724: BSF RDI,RDI *)
(*    1804068: BSF RDI,RDI *)
| 0x1b8724 => Some (4,
	Move (V_TEMP 0x68900) (Word 0x0 64) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x68b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68b00))) (
		Move R_RDI (Var (V_TEMP 0x68900))
	) (* else *) (
		Rep (Word 65 64) (
				Move (V_TEMP 0x68900) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Var R_RDI) (Var (V_TEMP 0x68900)))) (Word 0x1 64))) (Word 0x0 64))))) (Var (V_TEMP 0x68900)) (BinOp OP_PLUS (Var (V_TEMP 0x68900)) (Word 0x1 64)))
			) $;
		Move R_RDI (Var (V_TEMP 0x68900))
	)
)

(* 0x001b8728: MOV RAX,-0x1 *)
(*    1804072: MOV RAX,-0x1 *)
| 0x1b8728 => Some (7,
	Move R_RAX (Word 0xffffffffffffffff 64)
)

(* 0x001b872f: CMOVZ RDI,RAX *)
(*    1804079: CMOVZ RDI,RAX *)
| 0x1b872f => Some (4,
	Move (V_TEMP 0x7b800) (Var R_RAX) $;
	Move (V_TEMP 0x7b900) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x7b900))) (
		Jmp (Word 0x1b8733 64)
	) (* else *) (
		Nop
	) $;
	Move R_RDI (Var (V_TEMP 0x7b800))
)

(* 0x001b8733: LEA EAX,[RDI + 0x1] *)
(*    1804083: LEA EAX,[RDI + 0x1] *)
| 0x1b8733 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var (V_TEMP 0x8f00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001b8736: RET *)
(*    1804086: RET *)
| 0x1b8736 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx ffsl_amd64.
Proof. Picinae_typecheck. Qed.
