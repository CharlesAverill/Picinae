(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: match_wildcard
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_match_wildcard_amd64 : program := fun _ a => match a with

(* 0xffffffff81617b00: MOVZX ECX,byte ptr [RSI] *)
(* 18446744071585233664: MOVZX ECX,byte ptr [RSI] *)
| 0xffffffff81617b00 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81617b03: MOVZX EAX,byte ptr [RDI] *)
(* 18446744071585233667: MOVZX EAX,byte ptr [RDI] *)
| 0xffffffff81617b03 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RDI) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81617b06: MOV RDX,RDI *)
(* 18446744071585233670: MOV RDX,RDI *)
| 0xffffffff81617b06 => Some (3,
	Move R_RDX (Var R_RDI)
)

(* 0xffffffff81617b09: TEST CL,CL *)
(* 18446744071585233673: TEST CL,CL *)
| 0xffffffff81617b09 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Extract 7 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b0b: JZ 0xffffffff81617b4e *)
(* 18446744071585233675: JZ 0xffffffff81617b4e *)
| 0xffffffff81617b0b => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81617b4e 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81617b0d: MOV R8,RSI *)
(* 18446744071585233677: MOV R8,RSI *)
| 0xffffffff81617b0d => Some (3,
	Move R_R8 (Var R_RSI)
)

(* 0xffffffff81617b10: XOR R9D,R9D *)
(* 18446744071585233680: XOR R9D,R9D *)
| 0xffffffff81617b10 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (BinOp OP_XOR (Extract 31 0 (Var R_R9)) (Extract 31 0 (Var R_R9)))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R9)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R9)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b13: JMP 0xffffffff81617b32 *)
(* 18446744071585233683: JMP 0xffffffff81617b32 *)
| 0xffffffff81617b13 => Some (2,
	Jmp (Word 0xffffffff81617b32 64)
)

(* 0xffffffff81617b15: CMP CL,AL *)
(* 18446744071585233685: CMP CL,AL *)
| 0xffffffff81617b15 => Some (2,
	Move (V_TEMP 0x7d700) (Extract 7 0 (Var R_RCX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d700)) (Extract 7 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d700)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d700)) (Extract 7 0 (Var R_RAX))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d700)) (Extract 7 0 (Var R_RAX))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RAX)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7d900) (BinOp OP_MINUS (Var (V_TEMP 0x7d700)) (Extract 7 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d900)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d900)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d900)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b17: JZ 0xffffffff81617b3a *)
(* 18446744071585233687: JZ 0xffffffff81617b3a *)
| 0xffffffff81617b17 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81617b3a 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81617b19: TEST R9B,R9B *)
(* 18446744071585233689: TEST R9B,R9B *)
| 0xffffffff81617b19 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_R9)) (Extract 7 0 (Var R_R9))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b1c: JZ 0xffffffff81617b58 *)
(* 18446744071585233692: JZ 0xffffffff81617b58 *)
| 0xffffffff81617b1c => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81617b58 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81617b1e: ADD R8,0x1 *)
(* 18446744071585233694: ADD R8,0x1 *)
| 0xffffffff81617b1e => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_R8) (Word 0x1 64)) (Var R_R8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R8) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R8) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R8) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R8 (BinOp OP_PLUS (Var R_R8) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R8) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R8) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R8) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b22: MOVZX EAX,byte ptr [RDI] *)
(* 18446744071585233698: MOVZX EAX,byte ptr [RDI] *)
| 0xffffffff81617b22 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RDI) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81617b25: MOV RDX,RDI *)
(* 18446744071585233701: MOV RDX,RDI *)
| 0xffffffff81617b25 => Some (3,
	Move R_RDX (Var R_RDI)
)

(* 0xffffffff81617b28: MOV RSI,R8 *)
(* 18446744071585233704: MOV RSI,R8 *)
| 0xffffffff81617b28 => Some (3,
	Move R_RSI (Var R_R8)
)

(* 0xffffffff81617b2b: MOVZX ECX,byte ptr [RSI] *)
(* 18446744071585233707: MOVZX ECX,byte ptr [RSI] *)
| 0xffffffff81617b2b => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81617b2e: TEST CL,CL *)
(* 18446744071585233710: TEST CL,CL *)
| 0xffffffff81617b2e => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Extract 7 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b30: JZ 0xffffffff81617b4e *)
(* 18446744071585233712: JZ 0xffffffff81617b4e *)
| 0xffffffff81617b30 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81617b4e 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81617b32: CMP AL,0x2a *)
(* 18446744071585233714: CMP AL,0x2a *)
| 0xffffffff81617b32 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RAX)) (Word 0x2a 8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RAX)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0x2a 8)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0x2a 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2a 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7bb00) (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0x2a 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7bb00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7bb00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7bb00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b34: JZ 0xffffffff81617b5c *)
(* 18446744071585233716: JZ 0xffffffff81617b5c *)
| 0xffffffff81617b34 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81617b5c 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81617b36: CMP AL,0x3f *)
(* 18446744071585233718: CMP AL,0x3f *)
| 0xffffffff81617b36 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RAX)) (Word 0x3f 8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RAX)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0x3f 8)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0x3f 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x3f 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7bb00) (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0x3f 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7bb00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7bb00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7bb00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b38: JNZ 0xffffffff81617b15 *)
(* 18446744071585233720: JNZ 0xffffffff81617b15 *)
| 0xffffffff81617b38 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81617b15 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81617b3a: MOVZX ECX,byte ptr [RSI + 0x1] *)
(* 18446744071585233722: MOVZX ECX,byte ptr [RSI + 0x1] *)
| 0xffffffff81617b3a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x1 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81617b3e: MOVZX EAX,byte ptr [RDX + 0x1] *)
(* 18446744071585233726: MOVZX EAX,byte ptr [RDX + 0x1] *)
| 0xffffffff81617b3e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81617b42: ADD RSI,0x1 *)
(* 18446744071585233730: ADD RSI,0x1 *)
| 0xffffffff81617b42 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x1 64)) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b46: ADD RDX,0x1 *)
(* 18446744071585233734: ADD RDX,0x1 *)
| 0xffffffff81617b46 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b4a: TEST CL,CL *)
(* 18446744071585233738: TEST CL,CL *)
| 0xffffffff81617b4a => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Extract 7 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b4c: JNZ 0xffffffff81617b32 *)
(* 18446744071585233740: JNZ 0xffffffff81617b32 *)
| 0xffffffff81617b4c => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81617b32 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81617b4e: CMP AL,0x2a *)
(* 18446744071585233742: CMP AL,0x2a *)
| 0xffffffff81617b4e => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RAX)) (Word 0x2a 8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RAX)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0x2a 8)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0x2a 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2a 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7bb00) (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0x2a 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7bb00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7bb00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7bb00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b50: JZ 0xffffffff81617b76 *)
(* 18446744071585233744: JZ 0xffffffff81617b76 *)
| 0xffffffff81617b50 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81617b76 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81617b52: TEST AL,AL *)
(* 18446744071585233746: TEST AL,AL *)
| 0xffffffff81617b52 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_RAX)) (Extract 7 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b54: SETZ R9B *)
(* 18446744071585233748: SETZ R9B *)
| 0xffffffff81617b54 => Some (4,
	Move R_R9 (Concat (Extract 63 8 (Var R_R9)) (Cast CAST_UNSIGNED 8 (Var R_ZF)))
)

(* 0xffffffff81617b58: MOV EAX,R9D *)
(* 18446744071585233752: MOV EAX,R9D *)
| 0xffffffff81617b58 => Some (3,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_R9))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81617b5b: RET *)
(* 18446744071585233755: RET *)
| 0xffffffff81617b5b => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81617b5c: MOVZX EAX,byte ptr [RDX + 0x1] *)
(* 18446744071585233756: MOVZX EAX,byte ptr [RDX + 0x1] *)
| 0xffffffff81617b5c => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81617b60: LEA RDI,[RDX + 0x1] *)
(* 18446744071585233760: LEA RDI,[RDX + 0x1] *)
| 0xffffffff81617b60 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move R_RDI (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81617b64: TEST AL,AL *)
(* 18446744071585233764: TEST AL,AL *)
| 0xffffffff81617b64 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_RAX)) (Extract 7 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b66: JZ 0xffffffff81617b82 *)
(* 18446744071585233766: JZ 0xffffffff81617b82 *)
| 0xffffffff81617b66 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81617b82 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81617b68: MOV RDX,RDI *)
(* 18446744071585233768: MOV RDX,RDI *)
| 0xffffffff81617b68 => Some (3,
	Move R_RDX (Var R_RDI)
)

(* 0xffffffff81617b6b: MOV R8,RSI *)
(* 18446744071585233771: MOV R8,RSI *)
| 0xffffffff81617b6b => Some (3,
	Move R_R8 (Var R_RSI)
)

(* 0xffffffff81617b6e: MOV R9D,0x1 *)
(* 18446744071585233774: MOV R9D,0x1 *)
| 0xffffffff81617b6e => Some (6,
	Move R_R9 (Word 0x1 64)
)

(* 0xffffffff81617b74: JMP 0xffffffff81617b2b *)
(* 18446744071585233780: JMP 0xffffffff81617b2b *)
| 0xffffffff81617b74 => Some (2,
	Jmp (Word 0xffffffff81617b2b 64)
)

(* 0xffffffff81617b76: MOVZX EAX,byte ptr [RDX + 0x1] *)
(* 18446744071585233782: MOVZX EAX,byte ptr [RDX + 0x1] *)
| 0xffffffff81617b76 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81617b7a: TEST AL,AL *)
(* 18446744071585233786: TEST AL,AL *)
| 0xffffffff81617b7a => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_RAX)) (Extract 7 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81617b7c: SETZ R9B *)
(* 18446744071585233788: SETZ R9B *)
| 0xffffffff81617b7c => Some (4,
	Move R_R9 (Concat (Extract 63 8 (Var R_R9)) (Cast CAST_UNSIGNED 8 (Var R_ZF)))
)

(* 0xffffffff81617b80: JMP 0xffffffff81617b58 *)
(* 18446744071585233792: JMP 0xffffffff81617b58 *)
| 0xffffffff81617b80 => Some (2,
	Jmp (Word 0xffffffff81617b58 64)
)

(* 0xffffffff81617b82: MOV R9D,0x1 *)
(* 18446744071585233794: MOV R9D,0x1 *)
| 0xffffffff81617b82 => Some (6,
	Move R_R9 (Word 0x1 64)
)

(* 0xffffffff81617b88: MOV EAX,R9D *)
(* 18446744071585233800: MOV EAX,R9D *)
| 0xffffffff81617b88 => Some (3,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_R9))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81617b8b: RET *)
(* 18446744071585233803: RET *)
| 0xffffffff81617b8b => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_match_wildcard_amd64.
Proof. Picinae_typecheck. Qed.
