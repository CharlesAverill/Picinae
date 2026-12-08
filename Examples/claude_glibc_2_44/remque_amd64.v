(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: remque
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition remque_amd64 : program := fun _ a => match a with

(* 0x002360a0: ENDBR64 *)
(*    2318496: ENDBR64 *)
| 0x2360a0 => Some (4,
	Nop
)

(* 0x002360a4: MOV RDX,qword ptr [RDI] *)
(*    2318500: MOV RDX,qword ptr [RDI] *)
| 0x2360a4 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0x002360a7: MOV RAX,qword ptr [RDI + 0x8] *)
(*    2318503: MOV RAX,qword ptr [RDI + 0x8] *)
| 0x2360a7 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0x002360ab: TEST RDX,RDX *)
(*    2318507: TEST RDX,RDX *)
| 0x2360ab => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RDX) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x002360ae: JZ 0x002360b4 *)
(*    2318510: JZ 0x002360b4 *)
| 0x2360ae => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x2360b4 64)
	) (* else *) (
		Nop
	)
)

(* 0x002360b0: MOV qword ptr [RDX + 0x8],RAX *)
(*    2318512: MOV qword ptr [RDX + 0x8],RAX *)
| 0x2360b0 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x002360b4: TEST RAX,RAX *)
(*    2318516: TEST RAX,RAX *)
| 0x2360b4 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RAX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x002360b7: JZ 0x002360bc *)
(*    2318519: JZ 0x002360bc *)
| 0x2360b7 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x2360bc 64)
	) (* else *) (
		Nop
	)
)

(* 0x002360b9: MOV qword ptr [RAX],RDX *)
(*    2318521: MOV qword ptr [RAX],RDX *)
| 0x2360b9 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x002360bc: RET *)
(*    2318524: RET *)
| 0x2360bc => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx remque_amd64.
Proof. Picinae_typecheck. Qed.
