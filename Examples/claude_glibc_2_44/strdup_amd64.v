(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: strdup
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strdup_amd64 : program := fun _ a => match a with

(* 0x001bb650: ENDBR64 *)
(*    1816144: ENDBR64 *)
| 0x1bb650 => Some (4,
	Nop
)

(* 0x001bb654: PUSH RBP *)
(*    1816148: PUSH RBP *)
| 0x1bb654 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001bb655: MOV RBP,RSP *)
(*    1816149: MOV RBP,RSP *)
| 0x1bb655 => Some (3,
	Move R_RBP (Var R_RSP)
)

(* 0x001bb658: PUSH R12 *)
(*    1816152: PUSH R12 *)
| 0x1bb658 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R12) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001bb65a: MOV R12,RDI *)
(*    1816154: MOV R12,RDI *)
| 0x1bb65a => Some (3,
	Move R_R12 (Var R_RDI)
)

(* 0x001bb65d: PUSH RBX *)
(*    1816157: PUSH RBX *)
| 0x1bb65d => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001bb65e: CALL 0x001284f0 *)
(*    1816158: CALL 0x001284f0 *)
| 0x1bb65e => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0x1bb663 64) LittleE 8) $;
	Jmp (Word 0x1284f0 64)
)

(* 0x001bb663: LEA RBX,[RAX + 0x1] *)
(*    1816163: LEA RBX,[RAX + 0x1] *)
| 0x1bb663 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_RBX (Var (V_TEMP 0x8f00))
)

(* 0x001bb667: MOV RDI,RBX *)
(*    1816167: MOV RDI,RBX *)
| 0x1bb667 => Some (3,
	Move R_RDI (Var R_RBX)
)

(* 0x001bb66a: CALL 0x001283e0 *)
(*    1816170: CALL 0x001283e0 *)
| 0x1bb66a => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0x1bb66f 64) LittleE 8) $;
	Jmp (Word 0x1283e0 64)
)

(* 0x001bb66f: TEST RAX,RAX *)
(*    1816175: TEST RAX,RAX *)
| 0x1bb66f => Some (3,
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

(* 0x001bb672: JZ 0x001bb689 *)
(*    1816178: JZ 0x001bb689 *)
| 0x1bb672 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1bb689 64)
	) (* else *) (
		Nop
	)
)

(* 0x001bb674: MOV RCX,RBX *)
(*    1816180: MOV RCX,RBX *)
| 0x1bb674 => Some (3,
	Move R_RCX (Var R_RBX)
)

(* 0x001bb677: MOV RDX,RBX *)
(*    1816183: MOV RDX,RBX *)
| 0x1bb677 => Some (3,
	Move R_RDX (Var R_RBX)
)

(* 0x001bb67a: MOV RSI,R12 *)
(*    1816186: MOV RSI,R12 *)
| 0x1bb67a => Some (3,
	Move R_RSI (Var R_R12)
)

(* 0x001bb67d: POP RBX *)
(*    1816189: POP RBX *)
| 0x1bb67d => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0x001bb67e: MOV RDI,RAX *)
(*    1816190: MOV RDI,RAX *)
| 0x1bb67e => Some (3,
	Move R_RDI (Var R_RAX)
)

(* 0x001bb681: POP R12 *)
(*    1816193: POP R12 *)
| 0x1bb681 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0x001bb683: POP RBP *)
(*    1816195: POP RBP *)
| 0x1bb683 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0x001bb684: JMP 0x001286e0 *)
(*    1816196: JMP 0x001286e0 *)
| 0x1bb684 => Some (5,
	Jmp (Word 0x1286e0 64)
)

(* 0x001bb689: POP RBX *)
(*    1816201: POP RBX *)
| 0x1bb689 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0x001bb68a: XOR EAX,EAX *)
(*    1816202: XOR EAX,EAX *)
| 0x1bb68a => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001bb68c: POP R12 *)
(*    1816204: POP R12 *)
| 0x1bb68c => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0x001bb68e: POP RBP *)
(*    1816206: POP RBP *)
| 0x1bb68e => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0x001bb68f: RET *)
(*    1816207: RET *)
| 0x1bb68f => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx strdup_amd64.
Proof. Picinae_typecheck. Qed.
