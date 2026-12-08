(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: strsep
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strsep_amd64 : program := fun _ a => match a with

(* 0x001bc5e0: ENDBR64 *)
(*    1820128: ENDBR64 *)
| 0x1bc5e0 => Some (4,
	Nop
)

(* 0x001bc5e4: PUSH RBP *)
(*    1820132: PUSH RBP *)
| 0x1bc5e4 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001bc5e5: MOV RBP,RSP *)
(*    1820133: MOV RBP,RSP *)
| 0x1bc5e5 => Some (3,
	Move R_RBP (Var R_RSP)
)

(* 0x001bc5e8: PUSH R12 *)
(*    1820136: PUSH R12 *)
| 0x1bc5e8 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R12) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001bc5ea: PUSH RBX *)
(*    1820138: PUSH RBX *)
| 0x1bc5ea => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001bc5eb: MOV RBX,qword ptr [RDI] *)
(*    1820139: MOV RBX,qword ptr [RDI] *)
| 0x1bc5eb => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move R_RBX (Var (V_TEMP 0x23e00))
)

(* 0x001bc5ee: TEST RBX,RBX *)
(*    1820142: TEST RBX,RBX *)
| 0x1bc5ee => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RBX) (Var R_RBX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001bc5f1: JZ 0x001bc611 *)
(*    1820145: JZ 0x001bc611 *)
| 0x1bc5f1 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1bc611 64)
	) (* else *) (
		Nop
	)
)

(* 0x001bc5f3: MOV R12,RDI *)
(*    1820147: MOV R12,RDI *)
| 0x1bc5f3 => Some (3,
	Move R_R12 (Var R_RDI)
)

(* 0x001bc5f6: MOV RDI,RBX *)
(*    1820150: MOV RDI,RBX *)
| 0x1bc5f6 => Some (3,
	Move R_RDI (Var R_RBX)
)

(* 0x001bc5f9: CALL 0x001285d0 *)
(*    1820153: CALL 0x001285d0 *)
| 0x1bc5f9 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0x1bc5fe 64) LittleE 8) $;
	Jmp (Word 0x1285d0 64)
)

(* 0x001bc5fe: ADD RAX,RBX *)
(*    1820158: ADD RAX,RBX *)
| 0x1bc5fe => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Var R_RBX)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Var R_RBX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Var R_RBX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001bc601: CMP byte ptr [RAX],0x0 *)
(*    1820161: CMP byte ptr [RAX],0x0 *)
| 0x1bc601 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RAX) LittleE 1) $;
	Move (V_TEMP 0x7c200) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7c200)) (Word 0x0 8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7c200)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7c400) (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7c400)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7c400)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7c400)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001bc604: JZ 0x001bc620 *)
(*    1820164: JZ 0x001bc620 *)
| 0x1bc604 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1bc620 64)
	) (* else *) (
		Nop
	)
)

(* 0x001bc606: MOV byte ptr [RAX],0x0 *)
(*    1820166: MOV byte ptr [RAX],0x0 *)
| 0x1bc606 => Some (3,
	Move (V_TEMP 0xd200) (Word 0x0 8) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001bc609: ADD RAX,0x1 *)
(*    1820169: ADD RAX,0x1 *)
| 0x1bc609 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001bc60d: MOV qword ptr [R12],RAX *)
(*    1820173: MOV qword ptr [R12],RAX *)
| 0x1bc60d => Some (4,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_R12) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001bc611: MOV RAX,RBX *)
(*    1820177: MOV RAX,RBX *)
| 0x1bc611 => Some (3,
	Move R_RAX (Var R_RBX)
)

(* 0x001bc614: POP RBX *)
(*    1820180: POP RBX *)
| 0x1bc614 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0x001bc615: POP R12 *)
(*    1820181: POP R12 *)
| 0x1bc615 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0x001bc617: POP RBP *)
(*    1820183: POP RBP *)
| 0x1bc617 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0x001bc618: RET *)
(*    1820184: RET *)
| 0x1bc618 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001bc620: MOV qword ptr [R12],0x0 *)
(*    1820192: MOV qword ptr [R12],0x0 *)
| 0x1bc620 => Some (8,
	Move (V_TEMP 0xd500) (Word 0x0 64) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_R12) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001bc628: MOV RAX,RBX *)
(*    1820200: MOV RAX,RBX *)
| 0x1bc628 => Some (3,
	Move R_RAX (Var R_RBX)
)

(* 0x001bc62b: POP RBX *)
(*    1820203: POP RBX *)
| 0x1bc62b => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0x001bc62c: POP R12 *)
(*    1820204: POP R12 *)
| 0x1bc62c => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0x001bc62e: POP RBP *)
(*    1820206: POP RBP *)
| 0x1bc62e => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0x001bc62f: RET *)
(*    1820207: RET *)
| 0x1bc62f => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx strsep_amd64.
Proof. Picinae_typecheck. Qed.
