(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: swab
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition swab_amd64 : program := fun _ a => match a with

(* 0x001c1460: ENDBR64 *)
(*    1840224: ENDBR64 *)
| 0x1c1460 => Some (4,
	Nop
)

(* 0x001c1464: AND RDX,-0x2 *)
(*    1840228: AND RDX,-0x2 *)
| 0x1c1464 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_AND (Var R_RDX) (Word 0xfffffffffffffffe 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1468: CMP RDX,0x1 *)
(*    1840232: CMP RDX,0x1 *)
| 0x1c1468 => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0x1 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x1 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c146c: JLE 0x001c16be *)
(*    1840236: JLE 0x001c16be *)
| 0x1c146c => Some (6,
	Move (V_TEMP 0x25d00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x25f00) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Var (V_TEMP 0x25d00))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25f00))) (
		Jmp (Word 0x1c16be 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1472: LEA RAX,[RDX + -0x2] *)
(*    1840242: LEA RAX,[RDX + -0x2] *)
| 0x1c1472 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffffe 64)) $;
	Move R_RAX (Var (V_TEMP 0x8f00))
)

(* 0x001c1476: MOV R10,RDX *)
(*    1840246: MOV R10,RDX *)
| 0x1c1476 => Some (3,
	Move R_R10 (Var R_RDX)
)

(* 0x001c1479: CMP RAX,0x5 *)
(*    1840249: CMP RAX,0x5 *)
| 0x1c1479 => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0x5 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x5 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x5 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x5 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x5 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c147d: JBE 0x001c16a4 *)
(*    1840253: JBE 0x001c16a4 *)
| 0x1c147d => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c16a4 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1483: LEA RCX,[RSI + RAX*0x1 + 0xd] *)
(*    1840259: LEA RCX,[RSI + RAX*0x1 + 0xd] *)
| 0x1c1483 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xd 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RCX (Var (V_TEMP 0xa100))
)

(* 0x001c1488: LEA R9,[RDI + RDX*0x1 + -0x4] *)
(*    1840264: LEA R9,[RDI + RDX*0x1 + -0x4] *)
| 0x1c1488 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffc 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_R9 (Var (V_TEMP 0xa100))
)

(* 0x001c148d: SUB RCX,R9 *)
(*    1840269: SUB RCX,R9 *)
| 0x1c148d => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RCX) (Var R_R9)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RCX) (Var R_R9)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RCX) (Var R_R9)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R9) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (BinOp OP_MINUS (Var R_RCX) (Var R_R9)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1490: CMP RCX,0xe *)
(*    1840272: CMP RCX,0xe *)
| 0x1c1490 => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RCX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0xe 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xe 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xe 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xe 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xe 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1494: JBE 0x001c16a4 *)
(*    1840276: JBE 0x001c16a4 *)
| 0x1c1494 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c16a4 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c149a: PUSH RBP *)
(*    1840282: PUSH RBP *)
| 0x1c149a => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001c149b: MOV RCX,RDX *)
(*    1840283: MOV RCX,RDX *)
| 0x1c149b => Some (3,
	Move R_RCX (Var R_RDX)
)

(* 0x001c149e: SHR RCX,0x1 *)
(*    1840286: SHR RCX,0x1 *)
| 0x1c149e => Some (3,
	Move (V_TEMP 0xe1a00) (BinOp OP_AND (Var R_RCX) (Word 0x1 64)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1a00)) (Word 0x0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_RSHIFT (Var R_RCX) (Word 1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c14a1: MOV RBP,RSP *)
(*    1840289: MOV RBP,RSP *)
| 0x1c14a1 => Some (3,
	Move R_RBP (Var R_RSP)
)

(* 0x001c14a4: PUSH R15 *)
(*    1840292: PUSH R15 *)
| 0x1c14a4 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R15) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001c14a6: PUSH R14 *)
(*    1840294: PUSH R14 *)
| 0x1c14a6 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R14) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001c14a8: PUSH R13 *)
(*    1840296: PUSH R13 *)
| 0x1c14a8 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R13) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001c14aa: PUSH R12 *)
(*    1840298: PUSH R12 *)
| 0x1c14aa => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R12) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001c14ac: PUSH RBX *)
(*    1840300: PUSH RBX *)
| 0x1c14ac => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001c14ad: CMP RAX,0xd *)
(*    1840301: CMP RAX,0xd *)
| 0x1c14ad => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0xd 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xd 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xd 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xd 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xd 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c14b1: JBE 0x001c16bf *)
(*    1840305: JBE 0x001c16bf *)
| 0x1c14b1 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c16bf 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c14b7: LEA R8,[RSI + RAX*0x1 + -0xe] *)
(*    1840311: LEA R8,[RSI + RAX*0x1 + -0xe] *)
| 0x1c14b7 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff2 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_R8 (Var (V_TEMP 0xa100))
)

(* 0x001c14bc: MOV R9,RDX *)
(*    1840316: MOV R9,RDX *)
| 0x1c14bc => Some (3,
	Move R_R9 (Var R_RDX)
)

(* 0x001c14bf: ADD RAX,RDI *)
(*    1840319: ADD RAX,RDI *)
| 0x1c14bf => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c14c2: MOV R11,RDX *)
(*    1840322: MOV R11,RDX *)
| 0x1c14c2 => Some (3,
	Move R_R11 (Var R_RDX)
)

(* 0x001c14c5: AND R9,-0x10 *)
(*    1840325: AND R9,-0x10 *)
| 0x1c14c5 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R9 (BinOp OP_AND (Var R_R9) (Word 0xfffffffffffffff0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R9) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R9) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R9) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c14c9: MOV R12,RAX *)
(*    1840329: MOV R12,RAX *)
| 0x1c14c9 => Some (3,
	Move R_R12 (Var R_RAX)
)

(* 0x001c14cc: MOV qword ptr [RBP + -0x38],RDX *)
(*    1840332: MOV qword ptr [RBP + -0x38],RDX *)
| 0x1c14cc => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffc8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001c14d0: SHR R11,0x4 *)
(*    1840336: SHR R11,0x4 *)
| 0x1c14d0 => Some (4,
	Move (V_TEMP 0xe2200) (BinOp OP_AND (Word 0x4 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xe2300) (Var R_R11) $;
	Move R_R11 (BinOp OP_RSHIFT (Var R_R11) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xe2200)))) $;
	Move (V_TEMP 0x5ed00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe2200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5ee00) (BinOp OP_MINUS (Var (V_TEMP 0xe2200)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5ef00) (BinOp OP_RSHIFT (Var (V_TEMP 0xe2300)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5ee00)))) $;
	Move (V_TEMP 0x5f000) (BinOp OP_AND (Var (V_TEMP 0x5ef00)) (Word 0x1 64)) $;
	Move (V_TEMP 0x5f200) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5f000)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5f300) (BinOp OP_XOR (Var (V_TEMP 0x5ed00)) (Word 1 8)) $;
	Move (V_TEMP 0x5f400) (BinOp OP_AND (Var (V_TEMP 0x5f300)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5f500) (BinOp OP_AND (Var (V_TEMP 0x5ed00)) (Var (V_TEMP 0x5f200))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5f400)) (Var (V_TEMP 0x5f500)))) $;
	Move (V_TEMP 0x5f800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe2200)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5fa00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe2300)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5fb00) (BinOp OP_XOR (Var (V_TEMP 0x5f800)) (Word 1 8)) $;
	Move (V_TEMP 0x5fc00) (BinOp OP_AND (Var (V_TEMP 0x5fb00)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5fd00) (BinOp OP_AND (Var (V_TEMP 0x5f800)) (Var (V_TEMP 0x5fa00))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5fc00)) (Var (V_TEMP 0x5fd00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe2200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R11) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R11) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_R11) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001c14d4: MOV qword ptr [RBP + -0x40],RDX *)
(*    1840340: MOV qword ptr [RBP + -0x40],RDX *)
| 0x1c14d4 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffc0 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001c14d8: SUB R12,R9 *)
(*    1840344: SUB R12,R9 *)
| 0x1c14d8 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_R12) (Var R_R9)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R12) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R12) (Var R_R9)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R12) (Var R_R9)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R9) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R12 (BinOp OP_MINUS (Var R_R12) (Var R_R9)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R12) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R12) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R12) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c14db: MOV R13,R11 *)
(*    1840347: MOV R13,R11 *)
| 0x1c14db => Some (3,
	Move R_R13 (Var R_R11)
)

(* 0x001c14de: MOV R14,RDI *)
(*    1840350: MOV R14,RDI *)
| 0x1c14de => Some (3,
	Move R_R14 (Var R_RDI)
)

(* 0x001c14e1: MOV qword ptr [RBP + -0x48],RCX *)
(*    1840353: MOV qword ptr [RBP + -0x48],RCX *)
| 0x1c14e1 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffb8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001c14e5: MOV R11,R12 *)
(*    1840357: MOV R11,R12 *)
| 0x1c14e5 => Some (3,
	Move R_R11 (Var R_R12)
)

(* 0x001c14e8: MOV R15,RSI *)
(*    1840360: MOV R15,RSI *)
| 0x1c14e8 => Some (3,
	Move R_R15 (Var R_RSI)
)

(* 0x001c14eb: NOP dword ptr [RAX + RAX*0x1] *)
(*    1840363: NOP dword ptr [RAX + RAX*0x1] *)
| 0x1c14eb => Some (5,
	Move (V_TEMP 0xa200) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa400) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xa200)))
)

(* 0x001c14f0: MOVZX EDX,word ptr [RAX] *)
(*    1840368: MOVZX EDX,word ptr [RAX] *)
| 0x1c14f0 => Some (3,
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var R_RAX) LittleE 2) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001c14f3: SUB RAX,0x10 *)
(*    1840371: SUB RAX,0x10 *)
| 0x1c14f3 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Word 0x10 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0x10 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c14f7: SUB R8,0x10 *)
(*    1840375: SUB R8,0x10 *)
| 0x1c14f7 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_R8) (Word 0x10 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R8) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R8) (Word 0x10 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R8) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R8 (BinOp OP_MINUS (Var R_R8) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R8) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R8) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R8) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c14fb: MOVD XMM0,EDX *)
(*    1840379: MOVD XMM0,EDX *)
| 0x1c14fb => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RDX))))
)

(* 0x001c14ff: MOVZX EDX,word ptr [RAX + 0xc] *)
(*    1840383: MOVZX EDX,word ptr [RAX + 0xc] *)
| 0x1c14ff => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0xc 64)) $;
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001c1503: PINSRW XMM0,word ptr [RAX + 0xe],0x1 *)
(*    1840387: PINSRW XMM0,word ptr [RAX + 0xe],0x1 *)
| 0x1c1503 => Some (6,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0xe 64)) $;
	Move (V_TEMP 0x153500) (BinOp OP_AND (Word 0x1 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x153700) (BinOp OP_TIMES (Var (V_TEMP 0x153500)) (Word 0x10 8)) $;
	Move (V_TEMP 0x153900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x153700)) (Word 0x40 8))) $;
	Move (V_TEMP 0xd300) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move (V_TEMP 0x153a00) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd300))) $;
	Move (V_TEMP 0x153c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x153a00)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153700)))) $;
	Move (V_TEMP 0x153d00) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153700)))) $;
	Move (V_TEMP 0x153e00) (UnOp OP_NOT (Var (V_TEMP 0x153d00))) $;
	Move (V_TEMP 0x153f00) (BinOp OP_AND (Extract 63 0 (Var R_YMM0)) (Var (V_TEMP 0x153e00))) $;
	Move (V_TEMP 0x153c00) (BinOp OP_OR (Var (V_TEMP 0x153f00)) (Var (V_TEMP 0x153c00))) $;
	Move (V_TEMP 0xd300) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move (V_TEMP 0x154100) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd300))) $;
	Move (V_TEMP 0x154200) (BinOp OP_MINUS (Var (V_TEMP 0x153700)) (Word 0x40 8)) $;
	Move (V_TEMP 0x154400) (BinOp OP_LSHIFT (Var (V_TEMP 0x154100)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154200)))) $;
	Move (V_TEMP 0x154500) (BinOp OP_MINUS (Var (V_TEMP 0x153700)) (Word 0x40 8)) $;
	Move (V_TEMP 0x154600) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154500)))) $;
	Move (V_TEMP 0x154700) (UnOp OP_NOT (Var (V_TEMP 0x154600))) $;
	Move (V_TEMP 0x154800) (BinOp OP_AND (Extract 127 64 (Var R_YMM0)) (Var (V_TEMP 0x154700))) $;
	Move (V_TEMP 0x154400) (BinOp OP_OR (Var (V_TEMP 0x154800)) (Var (V_TEMP 0x154400))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153900))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x153c00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x153900)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 0 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x154a00) (BinOp OP_XOR (Var (V_TEMP 0x153900)) (Word 1 8)) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154a00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x154400))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x154a00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 64 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM0))))
)

(* 0x001c1509: MOVD XMM3,EDX *)
(*    1840393: MOVD XMM3,EDX *)
| 0x1c1509 => Some (4,
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RDX))))
)

(* 0x001c150d: MOVZX EDX,word ptr [RAX + 0x8] *)
(*    1840397: MOVZX EDX,word ptr [RAX + 0x8] *)
| 0x1c150d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001c1511: PINSRW XMM3,word ptr [RAX + 0xa],0x1 *)
(*    1840401: PINSRW XMM3,word ptr [RAX + 0xa],0x1 *)
| 0x1c1511 => Some (6,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0xa 64)) $;
	Move (V_TEMP 0x153500) (BinOp OP_AND (Word 0x1 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x153700) (BinOp OP_TIMES (Var (V_TEMP 0x153500)) (Word 0x10 8)) $;
	Move (V_TEMP 0x153900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x153700)) (Word 0x40 8))) $;
	Move (V_TEMP 0xd300) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move (V_TEMP 0x153a00) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd300))) $;
	Move (V_TEMP 0x153c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x153a00)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153700)))) $;
	Move (V_TEMP 0x153d00) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153700)))) $;
	Move (V_TEMP 0x153e00) (UnOp OP_NOT (Var (V_TEMP 0x153d00))) $;
	Move (V_TEMP 0x153f00) (BinOp OP_AND (Extract 63 0 (Var R_YMM3)) (Var (V_TEMP 0x153e00))) $;
	Move (V_TEMP 0x153c00) (BinOp OP_OR (Var (V_TEMP 0x153f00)) (Var (V_TEMP 0x153c00))) $;
	Move (V_TEMP 0xd300) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move (V_TEMP 0x154100) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd300))) $;
	Move (V_TEMP 0x154200) (BinOp OP_MINUS (Var (V_TEMP 0x153700)) (Word 0x40 8)) $;
	Move (V_TEMP 0x154400) (BinOp OP_LSHIFT (Var (V_TEMP 0x154100)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154200)))) $;
	Move (V_TEMP 0x154500) (BinOp OP_MINUS (Var (V_TEMP 0x153700)) (Word 0x40 8)) $;
	Move (V_TEMP 0x154600) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154500)))) $;
	Move (V_TEMP 0x154700) (UnOp OP_NOT (Var (V_TEMP 0x154600))) $;
	Move (V_TEMP 0x154800) (BinOp OP_AND (Extract 127 64 (Var R_YMM3)) (Var (V_TEMP 0x154700))) $;
	Move (V_TEMP 0x154400) (BinOp OP_OR (Var (V_TEMP 0x154800)) (Var (V_TEMP 0x154400))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153900))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x153c00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x153900)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 0 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x154a00) (BinOp OP_XOR (Var (V_TEMP 0x153900)) (Word 1 8)) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154a00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x154400))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x154a00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 64 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM3))))
)

(* 0x001c1517: MOVD XMM1,EDX *)
(*    1840407: MOVD XMM1,EDX *)
| 0x1c1517 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RDX))))
)

(* 0x001c151b: MOVZX EDX,word ptr [RAX + 0x4] *)
(*    1840411: MOVZX EDX,word ptr [RAX + 0x4] *)
| 0x1c151b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x4 64)) $;
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001c151f: PINSRW XMM1,word ptr [RAX + 0x6],0x1 *)
(*    1840415: PINSRW XMM1,word ptr [RAX + 0x6],0x1 *)
| 0x1c151f => Some (6,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x6 64)) $;
	Move (V_TEMP 0x153500) (BinOp OP_AND (Word 0x1 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x153700) (BinOp OP_TIMES (Var (V_TEMP 0x153500)) (Word 0x10 8)) $;
	Move (V_TEMP 0x153900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x153700)) (Word 0x40 8))) $;
	Move (V_TEMP 0xd300) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move (V_TEMP 0x153a00) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd300))) $;
	Move (V_TEMP 0x153c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x153a00)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153700)))) $;
	Move (V_TEMP 0x153d00) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153700)))) $;
	Move (V_TEMP 0x153e00) (UnOp OP_NOT (Var (V_TEMP 0x153d00))) $;
	Move (V_TEMP 0x153f00) (BinOp OP_AND (Extract 63 0 (Var R_YMM1)) (Var (V_TEMP 0x153e00))) $;
	Move (V_TEMP 0x153c00) (BinOp OP_OR (Var (V_TEMP 0x153f00)) (Var (V_TEMP 0x153c00))) $;
	Move (V_TEMP 0xd300) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move (V_TEMP 0x154100) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd300))) $;
	Move (V_TEMP 0x154200) (BinOp OP_MINUS (Var (V_TEMP 0x153700)) (Word 0x40 8)) $;
	Move (V_TEMP 0x154400) (BinOp OP_LSHIFT (Var (V_TEMP 0x154100)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154200)))) $;
	Move (V_TEMP 0x154500) (BinOp OP_MINUS (Var (V_TEMP 0x153700)) (Word 0x40 8)) $;
	Move (V_TEMP 0x154600) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154500)))) $;
	Move (V_TEMP 0x154700) (UnOp OP_NOT (Var (V_TEMP 0x154600))) $;
	Move (V_TEMP 0x154800) (BinOp OP_AND (Extract 127 64 (Var R_YMM1)) (Var (V_TEMP 0x154700))) $;
	Move (V_TEMP 0x154400) (BinOp OP_OR (Var (V_TEMP 0x154800)) (Var (V_TEMP 0x154400))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153900))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x153c00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x153900)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 0 (Var R_YMM1))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x154a00) (BinOp OP_XOR (Var (V_TEMP 0x153900)) (Word 1 8)) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154a00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x154400))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x154a00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 64 (Var R_YMM1))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM1))))
)

(* 0x001c1525: PUNPCKLDQ XMM0,XMM3 *)
(*    1840421: PUNPCKLDQ XMM0,XMM3 *)
| 0x1c1525 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 63 32 (Var R_YMM3)) (Extract 95 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 63 32 (Var R_YMM0)) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 31 0 (Var R_YMM3)) (Extract 31 0 (Var R_YMM0))))
)

(* 0x001c1529: MOVD XMM2,EDX *)
(*    1840425: MOVD XMM2,EDX *)
| 0x1c1529 => Some (4,
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RDX))))
)

(* 0x001c152d: PINSRW XMM2,word ptr [RAX + 0x2],0x1 *)
(*    1840429: PINSRW XMM2,word ptr [RAX + 0x2],0x1 *)
| 0x1c152d => Some (6,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x2 64)) $;
	Move (V_TEMP 0x153500) (BinOp OP_AND (Word 0x1 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x153700) (BinOp OP_TIMES (Var (V_TEMP 0x153500)) (Word 0x10 8)) $;
	Move (V_TEMP 0x153900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x153700)) (Word 0x40 8))) $;
	Move (V_TEMP 0xd300) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move (V_TEMP 0x153a00) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd300))) $;
	Move (V_TEMP 0x153c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x153a00)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153700)))) $;
	Move (V_TEMP 0x153d00) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153700)))) $;
	Move (V_TEMP 0x153e00) (UnOp OP_NOT (Var (V_TEMP 0x153d00))) $;
	Move (V_TEMP 0x153f00) (BinOp OP_AND (Extract 63 0 (Var R_YMM2)) (Var (V_TEMP 0x153e00))) $;
	Move (V_TEMP 0x153c00) (BinOp OP_OR (Var (V_TEMP 0x153f00)) (Var (V_TEMP 0x153c00))) $;
	Move (V_TEMP 0xd300) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move (V_TEMP 0x154100) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd300))) $;
	Move (V_TEMP 0x154200) (BinOp OP_MINUS (Var (V_TEMP 0x153700)) (Word 0x40 8)) $;
	Move (V_TEMP 0x154400) (BinOp OP_LSHIFT (Var (V_TEMP 0x154100)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154200)))) $;
	Move (V_TEMP 0x154500) (BinOp OP_MINUS (Var (V_TEMP 0x153700)) (Word 0x40 8)) $;
	Move (V_TEMP 0x154600) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154500)))) $;
	Move (V_TEMP 0x154700) (UnOp OP_NOT (Var (V_TEMP 0x154600))) $;
	Move (V_TEMP 0x154800) (BinOp OP_AND (Extract 127 64 (Var R_YMM2)) (Var (V_TEMP 0x154700))) $;
	Move (V_TEMP 0x154400) (BinOp OP_OR (Var (V_TEMP 0x154800)) (Var (V_TEMP 0x154400))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153900))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x153c00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x153900)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 0 (Var R_YMM2))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x154a00) (BinOp OP_XOR (Var (V_TEMP 0x153900)) (Word 1 8)) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x154a00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x154400))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x154a00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 64 (Var R_YMM2))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM2))))
)

(* 0x001c1533: PUNPCKLDQ XMM1,XMM2 *)
(*    1840435: PUNPCKLDQ XMM1,XMM2 *)
| 0x1c1533 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 63 32 (Var R_YMM2)) (Extract 95 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 63 32 (Var R_YMM1)) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 31 0 (Var R_YMM2)) (Extract 31 0 (Var R_YMM1))))
)

(* 0x001c1537: PUNPCKLQDQ XMM0,XMM1 *)
(*    1840439: PUNPCKLQDQ XMM0,XMM1 *)
| 0x1c1537 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 63 0 (Var R_YMM1)) (Extract 63 0 (Var R_YMM0))))
)

(* 0x001c153b: MOVDQA XMM1,XMM0 *)
(*    1840443: MOVDQA XMM1,XMM0 *)
| 0x1c153b => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Extract 127 0 (Var R_YMM0)))
)

(* 0x001c153f: PSLLW XMM0,0x8 *)
(*    1840447: PSLLW XMM0,0x8 *)
| 0x1c153f => Some (5,
	Move (V_TEMP 0x177700) (Extract 127 0 (Var R_YMM0)) $;
	Move (V_TEMP 0x177800) (Word 0x8 64) $;
	Move (V_TEMP 0x177900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x177800)) (Word 0x10 64))) $;
	Move (V_TEMP 0x177b00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x177900))) $;
	Move (V_TEMP 0x177d00) (BinOp OP_MINUS (Word 0x0 16) (Var (V_TEMP 0x177b00))) $;
	Move (V_TEMP 0x177e00) (Extract 15 0 (Var (V_TEMP 0x177800))) $;
	Move (V_TEMP 0x178000) (BinOp OP_AND (Extract 15 0 (Var (V_TEMP 0x177700))) (Word 0xffff 16)) $;
	Move (V_TEMP 0x178100) (BinOp OP_LSHIFT (Var (V_TEMP 0x178000)) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (BinOp OP_AND (Var (V_TEMP 0x178100)) (Var (V_TEMP 0x177d00)))) $;
	Move (V_TEMP 0x178400) (BinOp OP_LSHIFT (Extract 31 16 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x178400)) (Var (V_TEMP 0x177d00))) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x178700) (BinOp OP_LSHIFT (Extract 47 32 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x178700)) (Var (V_TEMP 0x177d00))) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x178a00) (BinOp OP_LSHIFT (Extract 63 48 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x178a00)) (Var (V_TEMP 0x177d00))) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x178d00) (BinOp OP_LSHIFT (Extract 79 64 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x178d00)) (Var (V_TEMP 0x177d00))) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x179000) (BinOp OP_LSHIFT (Extract 95 80 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x179000)) (Var (V_TEMP 0x177d00))) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x179300) (BinOp OP_LSHIFT (Extract 111 96 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x179300)) (Var (V_TEMP 0x177d00))) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x179600) (BinOp OP_LSHIFT (Extract 127 112 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x179600)) (Var (V_TEMP 0x177d00))) (Extract 111 0 (Var R_YMM0))))
)

(* 0x001c1544: PSRLW XMM1,0x8 *)
(*    1840452: PSRLW XMM1,0x8 *)
| 0x1c1544 => Some (5,
	Move R_YMM1 (Concat (Extract 255 16 (Var R_YMM1)) (BinOp OP_RSHIFT (Extract 15 0 (Var R_YMM1)) (Word 8 16))) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 31 16 (Var R_YMM1)) (Word 8 16)) (Extract 15 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 48 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 47 32 (Var R_YMM1)) (Word 8 16)) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 63 48 (Var R_YMM1)) (Word 8 16)) (Extract 47 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 80 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 79 64 (Var R_YMM1)) (Word 8 16)) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 95 80 (Var R_YMM1)) (Word 8 16)) (Extract 79 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 112 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 111 96 (Var R_YMM1)) (Word 8 16)) (Extract 95 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 127 112 (Var R_YMM1)) (Word 8 16)) (Extract 111 0 (Var R_YMM1))))
)

(* 0x001c1549: POR XMM1,XMM0 *)
(*    1840457: POR XMM1,XMM0 *)
| 0x1c1549 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (BinOp OP_OR (Extract 127 0 (Var R_YMM1)) (Extract 127 0 (Var R_YMM0))))
)

(* 0x001c154d: PEXTRW R10D,XMM1,0x7 *)
(*    1840461: PEXTRW R10D,XMM1,0x7 *)
| 0x1c154d => Some (6,
	Move (V_TEMP 0x14d600) (BinOp OP_AND (Word 0x7 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x14d800) (BinOp OP_TIMES (Var (V_TEMP 0x14d600)) (Word 0x10 8)) $;
	Move (V_TEMP 0x14da00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x14d800)) (Word 0x40 8))) $;
	Move (V_TEMP 0x14dc00) (BinOp OP_RSHIFT (Extract 63 0 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14d800)))) $;
	Move (V_TEMP 0x14dd00) (BinOp OP_MINUS (Var (V_TEMP 0x14d800)) (Word 0x40 8)) $;
	Move (V_TEMP 0x14de00) (BinOp OP_RSHIFT (Extract 127 64 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14dd00)))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14da00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x14dc00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x14da00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Var (V_TEMP 0x14de00))) $;
	Move (V_TEMP 0x14db00) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) $;
	Move R_R10 (Concat (Extract 63 32 (Var R_R10)) (Cast CAST_UNSIGNED 32 (Extract 15 0 (Var (V_TEMP 0x14db00))))) $;
	Move R_R10 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R10)))
)

(* 0x001c1553: PEXTRW R9D,XMM1,0x5 *)
(*    1840467: PEXTRW R9D,XMM1,0x5 *)
| 0x1c1553 => Some (6,
	Move (V_TEMP 0x14d600) (BinOp OP_AND (Word 0x5 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x14d800) (BinOp OP_TIMES (Var (V_TEMP 0x14d600)) (Word 0x10 8)) $;
	Move (V_TEMP 0x14da00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x14d800)) (Word 0x40 8))) $;
	Move (V_TEMP 0x14dc00) (BinOp OP_RSHIFT (Extract 63 0 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14d800)))) $;
	Move (V_TEMP 0x14dd00) (BinOp OP_MINUS (Var (V_TEMP 0x14d800)) (Word 0x40 8)) $;
	Move (V_TEMP 0x14de00) (BinOp OP_RSHIFT (Extract 127 64 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14dd00)))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14da00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x14dc00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x14da00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Var (V_TEMP 0x14de00))) $;
	Move (V_TEMP 0x14db00) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) $;
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (Cast CAST_UNSIGNED 32 (Extract 15 0 (Var (V_TEMP 0x14db00))))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9)))
)

(* 0x001c1559: PEXTRW EDX,XMM1,0x1 *)
(*    1840473: PEXTRW EDX,XMM1,0x1 *)
| 0x1c1559 => Some (5,
	Move (V_TEMP 0x14d600) (BinOp OP_AND (Word 0x1 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x14d800) (BinOp OP_TIMES (Var (V_TEMP 0x14d600)) (Word 0x10 8)) $;
	Move (V_TEMP 0x14da00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x14d800)) (Word 0x40 8))) $;
	Move (V_TEMP 0x14dc00) (BinOp OP_RSHIFT (Extract 63 0 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14d800)))) $;
	Move (V_TEMP 0x14dd00) (BinOp OP_MINUS (Var (V_TEMP 0x14d800)) (Word 0x40 8)) $;
	Move (V_TEMP 0x14de00) (BinOp OP_RSHIFT (Extract 127 64 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14dd00)))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14da00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x14dc00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x14da00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Var (V_TEMP 0x14de00))) $;
	Move (V_TEMP 0x14db00) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Extract 15 0 (Var (V_TEMP 0x14db00))))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001c155e: PEXTRW ECX,XMM1,0x3 *)
(*    1840478: PEXTRW ECX,XMM1,0x3 *)
| 0x1c155e => Some (5,
	Move (V_TEMP 0x14d600) (BinOp OP_AND (Word 0x3 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x14d800) (BinOp OP_TIMES (Var (V_TEMP 0x14d600)) (Word 0x10 8)) $;
	Move (V_TEMP 0x14da00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x14d800)) (Word 0x40 8))) $;
	Move (V_TEMP 0x14dc00) (BinOp OP_RSHIFT (Extract 63 0 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14d800)))) $;
	Move (V_TEMP 0x14dd00) (BinOp OP_MINUS (Var (V_TEMP 0x14d800)) (Word 0x40 8)) $;
	Move (V_TEMP 0x14de00) (BinOp OP_RSHIFT (Extract 127 64 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14dd00)))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14da00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x14dc00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x14da00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Var (V_TEMP 0x14de00))) $;
	Move (V_TEMP 0x14db00) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Extract 15 0 (Var (V_TEMP 0x14db00))))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001c1563: PEXTRW EDI,XMM1,0x6 *)
(*    1840483: PEXTRW EDI,XMM1,0x6 *)
| 0x1c1563 => Some (5,
	Move (V_TEMP 0x14d600) (BinOp OP_AND (Word 0x6 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x14d800) (BinOp OP_TIMES (Var (V_TEMP 0x14d600)) (Word 0x10 8)) $;
	Move (V_TEMP 0x14da00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x14d800)) (Word 0x40 8))) $;
	Move (V_TEMP 0x14dc00) (BinOp OP_RSHIFT (Extract 63 0 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14d800)))) $;
	Move (V_TEMP 0x14dd00) (BinOp OP_MINUS (Var (V_TEMP 0x14d800)) (Word 0x40 8)) $;
	Move (V_TEMP 0x14de00) (BinOp OP_RSHIFT (Extract 127 64 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14dd00)))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14da00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x14dc00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x14da00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Var (V_TEMP 0x14de00))) $;
	Move (V_TEMP 0x14db00) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (Cast CAST_UNSIGNED 32 (Extract 15 0 (Var (V_TEMP 0x14db00))))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI)))
)

(* 0x001c1568: PEXTRW ESI,XMM1,0x4 *)
(*    1840488: PEXTRW ESI,XMM1,0x4 *)
| 0x1c1568 => Some (5,
	Move (V_TEMP 0x14d600) (BinOp OP_AND (Word 0x4 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x14d800) (BinOp OP_TIMES (Var (V_TEMP 0x14d600)) (Word 0x10 8)) $;
	Move (V_TEMP 0x14da00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x14d800)) (Word 0x40 8))) $;
	Move (V_TEMP 0x14dc00) (BinOp OP_RSHIFT (Extract 63 0 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14d800)))) $;
	Move (V_TEMP 0x14dd00) (BinOp OP_MINUS (Var (V_TEMP 0x14d800)) (Word 0x40 8)) $;
	Move (V_TEMP 0x14de00) (BinOp OP_RSHIFT (Extract 127 64 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14dd00)))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14da00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x14dc00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x14da00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Var (V_TEMP 0x14de00))) $;
	Move (V_TEMP 0x14db00) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Cast CAST_UNSIGNED 32 (Extract 15 0 (Var (V_TEMP 0x14db00))))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x001c156d: PEXTRW R12D,XMM1,0x2 *)
(*    1840493: PEXTRW R12D,XMM1,0x2 *)
| 0x1c156d => Some (6,
	Move (V_TEMP 0x14d600) (BinOp OP_AND (Word 0x2 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x14d800) (BinOp OP_TIMES (Var (V_TEMP 0x14d600)) (Word 0x10 8)) $;
	Move (V_TEMP 0x14da00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x14d800)) (Word 0x40 8))) $;
	Move (V_TEMP 0x14dc00) (BinOp OP_RSHIFT (Extract 63 0 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14d800)))) $;
	Move (V_TEMP 0x14dd00) (BinOp OP_MINUS (Var (V_TEMP 0x14d800)) (Word 0x40 8)) $;
	Move (V_TEMP 0x14de00) (BinOp OP_RSHIFT (Extract 127 64 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14dd00)))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14da00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x14dc00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x14da00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Var (V_TEMP 0x14de00))) $;
	Move (V_TEMP 0x14db00) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) $;
	Move R_R12 (Concat (Extract 63 32 (Var R_R12)) (Cast CAST_UNSIGNED 32 (Extract 15 0 (Var (V_TEMP 0x14db00))))) $;
	Move R_R12 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R12)))
)

(* 0x001c1573: PEXTRW EBX,XMM1,0x0 *)
(*    1840499: PEXTRW EBX,XMM1,0x0 *)
| 0x1c1573 => Some (5,
	Move (V_TEMP 0x14d600) (BinOp OP_AND (Word 0x0 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x14d800) (BinOp OP_TIMES (Var (V_TEMP 0x14d600)) (Word 0x10 8)) $;
	Move (V_TEMP 0x14da00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x14d800)) (Word 0x40 8))) $;
	Move (V_TEMP 0x14dc00) (BinOp OP_RSHIFT (Extract 63 0 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14d800)))) $;
	Move (V_TEMP 0x14dd00) (BinOp OP_MINUS (Var (V_TEMP 0x14d800)) (Word 0x40 8)) $;
	Move (V_TEMP 0x14de00) (BinOp OP_RSHIFT (Extract 127 64 (Var R_YMM1)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14dd00)))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x14da00))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x14dc00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x14da00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Var (V_TEMP 0x14de00))) $;
	Move (V_TEMP 0x14db00) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) $;
	Move R_RBX (Concat (Extract 63 32 (Var R_RBX)) (Cast CAST_UNSIGNED 32 (Extract 15 0 (Var (V_TEMP 0x14db00))))) $;
	Move R_RBX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RBX)))
)

(* 0x001c1578: MOVD XMM0,R10D *)
(*    1840504: MOVD XMM0,R10D *)
| 0x1c1578 => Some (5,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_R10))))
)

(* 0x001c157d: MOVD XMM3,R9D *)
(*    1840509: MOVD XMM3,R9D *)
| 0x1c157d => Some (5,
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_R9))))
)

(* 0x001c1582: MOVD XMM1,ECX *)
(*    1840514: MOVD XMM1,ECX *)
| 0x1c1582 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RCX))))
)

(* 0x001c1586: MOVD XMM2,EDX *)
(*    1840518: MOVD XMM2,EDX *)
| 0x1c1586 => Some (4,
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RDX))))
)

(* 0x001c158a: PINSRW XMM0,EDI,0x1 *)
(*    1840522: PINSRW XMM0,EDI,0x1 *)
| 0x1c158a => Some (5,
	Move (V_TEMP 0x151f00) (BinOp OP_AND (Word 0x1 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x152100) (BinOp OP_TIMES (Var (V_TEMP 0x151f00)) (Word 0x10 8)) $;
	Move (V_TEMP 0x152300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x152100)) (Word 0x40 8))) $;
	Move (V_TEMP 0x152400) (Cast CAST_UNSIGNED 64 (Extract 15 0 (Var R_RDI))) $;
	Move (V_TEMP 0x152600) (BinOp OP_LSHIFT (Var (V_TEMP 0x152400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152100)))) $;
	Move (V_TEMP 0x152700) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152100)))) $;
	Move (V_TEMP 0x152800) (UnOp OP_NOT (Var (V_TEMP 0x152700))) $;
	Move (V_TEMP 0x152900) (BinOp OP_AND (Extract 63 0 (Var R_YMM0)) (Var (V_TEMP 0x152800))) $;
	Move (V_TEMP 0x152600) (BinOp OP_OR (Var (V_TEMP 0x152900)) (Var (V_TEMP 0x152600))) $;
	Move (V_TEMP 0x152b00) (Cast CAST_UNSIGNED 64 (Extract 15 0 (Var R_RDI))) $;
	Move (V_TEMP 0x152c00) (BinOp OP_MINUS (Var (V_TEMP 0x152100)) (Word 0x40 8)) $;
	Move (V_TEMP 0x152e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x152b00)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152c00)))) $;
	Move (V_TEMP 0x152f00) (BinOp OP_MINUS (Var (V_TEMP 0x152100)) (Word 0x40 8)) $;
	Move (V_TEMP 0x153000) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152f00)))) $;
	Move (V_TEMP 0x153100) (UnOp OP_NOT (Var (V_TEMP 0x153000))) $;
	Move (V_TEMP 0x153200) (BinOp OP_AND (Extract 127 64 (Var R_YMM0)) (Var (V_TEMP 0x153100))) $;
	Move (V_TEMP 0x152e00) (BinOp OP_OR (Var (V_TEMP 0x153200)) (Var (V_TEMP 0x152e00))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152300))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x152600))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x152300)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 0 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x153400) (BinOp OP_XOR (Var (V_TEMP 0x152300)) (Word 1 8)) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153400))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x152e00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x153400)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 64 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM0))))
)

(* 0x001c158f: PINSRW XMM3,ESI,0x1 *)
(*    1840527: PINSRW XMM3,ESI,0x1 *)
| 0x1c158f => Some (5,
	Move (V_TEMP 0x151f00) (BinOp OP_AND (Word 0x1 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x152100) (BinOp OP_TIMES (Var (V_TEMP 0x151f00)) (Word 0x10 8)) $;
	Move (V_TEMP 0x152300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x152100)) (Word 0x40 8))) $;
	Move (V_TEMP 0x152400) (Cast CAST_UNSIGNED 64 (Extract 15 0 (Var R_RSI))) $;
	Move (V_TEMP 0x152600) (BinOp OP_LSHIFT (Var (V_TEMP 0x152400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152100)))) $;
	Move (V_TEMP 0x152700) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152100)))) $;
	Move (V_TEMP 0x152800) (UnOp OP_NOT (Var (V_TEMP 0x152700))) $;
	Move (V_TEMP 0x152900) (BinOp OP_AND (Extract 63 0 (Var R_YMM3)) (Var (V_TEMP 0x152800))) $;
	Move (V_TEMP 0x152600) (BinOp OP_OR (Var (V_TEMP 0x152900)) (Var (V_TEMP 0x152600))) $;
	Move (V_TEMP 0x152b00) (Cast CAST_UNSIGNED 64 (Extract 15 0 (Var R_RSI))) $;
	Move (V_TEMP 0x152c00) (BinOp OP_MINUS (Var (V_TEMP 0x152100)) (Word 0x40 8)) $;
	Move (V_TEMP 0x152e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x152b00)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152c00)))) $;
	Move (V_TEMP 0x152f00) (BinOp OP_MINUS (Var (V_TEMP 0x152100)) (Word 0x40 8)) $;
	Move (V_TEMP 0x153000) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152f00)))) $;
	Move (V_TEMP 0x153100) (UnOp OP_NOT (Var (V_TEMP 0x153000))) $;
	Move (V_TEMP 0x153200) (BinOp OP_AND (Extract 127 64 (Var R_YMM3)) (Var (V_TEMP 0x153100))) $;
	Move (V_TEMP 0x152e00) (BinOp OP_OR (Var (V_TEMP 0x153200)) (Var (V_TEMP 0x152e00))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152300))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x152600))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x152300)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 0 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x153400) (BinOp OP_XOR (Var (V_TEMP 0x152300)) (Word 1 8)) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153400))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x152e00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x153400)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 64 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM3))))
)

(* 0x001c1594: PINSRW XMM1,R12D,0x1 *)
(*    1840532: PINSRW XMM1,R12D,0x1 *)
| 0x1c1594 => Some (6,
	Move (V_TEMP 0x151f00) (BinOp OP_AND (Word 0x1 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x152100) (BinOp OP_TIMES (Var (V_TEMP 0x151f00)) (Word 0x10 8)) $;
	Move (V_TEMP 0x152300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x152100)) (Word 0x40 8))) $;
	Move (V_TEMP 0x152400) (Cast CAST_UNSIGNED 64 (Extract 15 0 (Var R_R12))) $;
	Move (V_TEMP 0x152600) (BinOp OP_LSHIFT (Var (V_TEMP 0x152400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152100)))) $;
	Move (V_TEMP 0x152700) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152100)))) $;
	Move (V_TEMP 0x152800) (UnOp OP_NOT (Var (V_TEMP 0x152700))) $;
	Move (V_TEMP 0x152900) (BinOp OP_AND (Extract 63 0 (Var R_YMM1)) (Var (V_TEMP 0x152800))) $;
	Move (V_TEMP 0x152600) (BinOp OP_OR (Var (V_TEMP 0x152900)) (Var (V_TEMP 0x152600))) $;
	Move (V_TEMP 0x152b00) (Cast CAST_UNSIGNED 64 (Extract 15 0 (Var R_R12))) $;
	Move (V_TEMP 0x152c00) (BinOp OP_MINUS (Var (V_TEMP 0x152100)) (Word 0x40 8)) $;
	Move (V_TEMP 0x152e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x152b00)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152c00)))) $;
	Move (V_TEMP 0x152f00) (BinOp OP_MINUS (Var (V_TEMP 0x152100)) (Word 0x40 8)) $;
	Move (V_TEMP 0x153000) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152f00)))) $;
	Move (V_TEMP 0x153100) (UnOp OP_NOT (Var (V_TEMP 0x153000))) $;
	Move (V_TEMP 0x153200) (BinOp OP_AND (Extract 127 64 (Var R_YMM1)) (Var (V_TEMP 0x153100))) $;
	Move (V_TEMP 0x152e00) (BinOp OP_OR (Var (V_TEMP 0x153200)) (Var (V_TEMP 0x152e00))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152300))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x152600))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x152300)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 0 (Var R_YMM1))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x153400) (BinOp OP_XOR (Var (V_TEMP 0x152300)) (Word 1 8)) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153400))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x152e00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x153400)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 64 (Var R_YMM1))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM1))))
)

(* 0x001c159a: PINSRW XMM2,EBX,0x1 *)
(*    1840538: PINSRW XMM2,EBX,0x1 *)
| 0x1c159a => Some (5,
	Move (V_TEMP 0x151f00) (BinOp OP_AND (Word 0x1 8) (Word 0x7 8)) $;
	Move (V_TEMP 0x152100) (BinOp OP_TIMES (Var (V_TEMP 0x151f00)) (Word 0x10 8)) $;
	Move (V_TEMP 0x152300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x152100)) (Word 0x40 8))) $;
	Move (V_TEMP 0x152400) (Cast CAST_UNSIGNED 64 (Extract 15 0 (Var R_RBX))) $;
	Move (V_TEMP 0x152600) (BinOp OP_LSHIFT (Var (V_TEMP 0x152400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152100)))) $;
	Move (V_TEMP 0x152700) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152100)))) $;
	Move (V_TEMP 0x152800) (UnOp OP_NOT (Var (V_TEMP 0x152700))) $;
	Move (V_TEMP 0x152900) (BinOp OP_AND (Extract 63 0 (Var R_YMM2)) (Var (V_TEMP 0x152800))) $;
	Move (V_TEMP 0x152600) (BinOp OP_OR (Var (V_TEMP 0x152900)) (Var (V_TEMP 0x152600))) $;
	Move (V_TEMP 0x152b00) (Cast CAST_UNSIGNED 64 (Extract 15 0 (Var R_RBX))) $;
	Move (V_TEMP 0x152c00) (BinOp OP_MINUS (Var (V_TEMP 0x152100)) (Word 0x40 8)) $;
	Move (V_TEMP 0x152e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x152b00)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152c00)))) $;
	Move (V_TEMP 0x152f00) (BinOp OP_MINUS (Var (V_TEMP 0x152100)) (Word 0x40 8)) $;
	Move (V_TEMP 0x153000) (BinOp OP_LSHIFT (Word 0xffff 64) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152f00)))) $;
	Move (V_TEMP 0x153100) (UnOp OP_NOT (Var (V_TEMP 0x153000))) $;
	Move (V_TEMP 0x153200) (BinOp OP_AND (Extract 127 64 (Var R_YMM2)) (Var (V_TEMP 0x153100))) $;
	Move (V_TEMP 0x152e00) (BinOp OP_OR (Var (V_TEMP 0x153200)) (Var (V_TEMP 0x152e00))) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x152300))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x152600))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x152300)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 0 (Var R_YMM2))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x153400) (BinOp OP_XOR (Var (V_TEMP 0x152300)) (Word 1 8)) $;
	Move (V_TEMP 0x0) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x153400))) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Var (V_TEMP 0x152e00))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x153400)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x200))) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 64 (Var R_YMM2))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM2))))
)

(* 0x001c159f: PUNPCKLDQ XMM0,XMM3 *)
(*    1840543: PUNPCKLDQ XMM0,XMM3 *)
| 0x1c159f => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 63 32 (Var R_YMM3)) (Extract 95 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 63 32 (Var R_YMM0)) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 31 0 (Var R_YMM3)) (Extract 31 0 (Var R_YMM0))))
)

(* 0x001c15a3: PUNPCKLDQ XMM1,XMM2 *)
(*    1840547: PUNPCKLDQ XMM1,XMM2 *)
| 0x1c15a3 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 63 32 (Var R_YMM2)) (Extract 95 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 63 32 (Var R_YMM1)) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 31 0 (Var R_YMM2)) (Extract 31 0 (Var R_YMM1))))
)

(* 0x001c15a7: PUNPCKLQDQ XMM0,XMM1 *)
(*    1840551: PUNPCKLQDQ XMM0,XMM1 *)
| 0x1c15a7 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 63 0 (Var R_YMM1)) (Extract 63 0 (Var R_YMM0))))
)

(* 0x001c15ab: MOVUPS xmmword ptr [R8 + 0x10],XMM0 *)
(*    1840555: MOVUPS xmmword ptr [R8 + 0x10],XMM0 *)
| 0x1c15ab => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R8) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c15b0: CMP RAX,R11 *)
(*    1840560: CMP RAX,R11 *)
| 0x1c15b0 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_R11)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R11)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R11)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R11) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R11)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c15b3: JNZ 0x001c14f0 *)
(*    1840563: JNZ 0x001c14f0 *)
| 0x1c15b3 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c14f0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c15b9: MOV RCX,qword ptr [RBP + -0x48] *)
(*    1840569: MOV RCX,qword ptr [RBP + -0x48] *)
| 0x1c15b9 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffb8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0x001c15bd: MOV RDX,qword ptr [RBP + -0x38] *)
(*    1840573: MOV RDX,qword ptr [RBP + -0x38] *)
| 0x1c15bd => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffc8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0x001c15c1: MOV RDI,R14 *)
(*    1840577: MOV RDI,R14 *)
| 0x1c15c1 => Some (3,
	Move R_RDI (Var R_R14)
)

(* 0x001c15c4: MOV RSI,R15 *)
(*    1840580: MOV RSI,R15 *)
| 0x1c15c4 => Some (3,
	Move R_RSI (Var R_R15)
)

(* 0x001c15c7: LEA R11,[R13*0x8] *)
(*    1840583: LEA R11,[R13*0x8] *)
| 0x1c15c7 => Some (8,
	Move (V_TEMP 0x9a00) (BinOp OP_TIMES (Var R_R13) (Word 0x8 64)) $;
	Move R_R11 (Var (V_TEMP 0x9a00))
)

(* 0x001c15cf: MOV R10,qword ptr [RBP + -0x40] *)
(*    1840591: MOV R10,qword ptr [RBP + -0x40] *)
| 0x1c15cf => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffc0 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_R10 (Var (V_TEMP 0x23e00))
)

(* 0x001c15d3: CMP R11,RCX *)
(*    1840595: CMP R11,RCX *)
| 0x1c15d3 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_R11) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c15d6: JZ 0x001c1684 *)
(*    1840598: JZ 0x001c1684 *)
| 0x1c15d6 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x1c1684 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c15dc: MOV RAX,R11 *)
(*    1840604: MOV RAX,R11 *)
| 0x1c15dc => Some (3,
	Move R_RAX (Var R_R11)
)

(* 0x001c15df: NEG RAX *)
(*    1840607: NEG RAX *)
| 0x1c15df => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var R_RAX) (Word 0x0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 64) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Word 0x0 64) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Word 0x0 64) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (UnOp OP_NEG (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c15e2: LEA RDX,[RDX + RAX*0x2] *)
(*    1840610: LEA RDX,[RDX + RAX*0x2] *)
| 0x1c15e2 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x2 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDX) (Var (V_TEMP 0x9300))) $;
	Move R_RDX (Var (V_TEMP 0x9500))
)

(* 0x001c15e6: LEA RAX,[RCX + -0x1] *)
(*    1840614: LEA RAX,[RCX + -0x1] *)
| 0x1c15e6 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0xffffffffffffffff 64)) $;
	Move R_RAX (Var (V_TEMP 0x8f00))
)

(* 0x001c15ea: SUB RAX,R11 *)
(*    1840618: SUB RAX,R11 *)
| 0x1c15ea => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_R11)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_R11)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_R11)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R11) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_R11)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c15ed: CMP RAX,0x2 *)
(*    1840621: CMP RAX,0x2 *)
| 0x1c15ed => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0x2 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x2 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x2 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x2 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c15f1: JBE 0x001c1636 *)
(*    1840625: JBE 0x001c1636 *)
| 0x1c15f1 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1636 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c15f3: LEA RCX,[RAX + 0x1] *)
(*    1840627: LEA RCX,[RAX + 0x1] *)
| 0x1c15f3 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_RCX (Var (V_TEMP 0x8f00))
)

(* 0x001c15f7: NOT R11 *)
(*    1840631: NOT R11 *)
| 0x1c15f7 => Some (3,
	Move R_R11 (UnOp OP_NOT (Var R_R11))
)

(* 0x001c15fa: LEA RAX,[R10 + R11*0x2] *)
(*    1840634: LEA RAX,[R10 + R11*0x2] *)
| 0x1c15fa => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_R11) (Word 0x2 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_R10) (Var (V_TEMP 0x9300))) $;
	Move R_RAX (Var (V_TEMP 0x9500))
)

(* 0x001c15fe: MOVQ XMM0,qword ptr [RDI + RAX*0x1 + -0x6] *)
(*    1840638: MOVQ XMM0,qword ptr [RDI + RAX*0x1 + -0x6] *)
| 0x1c15fe => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffa 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 8) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0xd500))))
)

(* 0x001c1604: PSHUFLW XMM0,XMM0,0x1b *)
(*    1840644: PSHUFLW XMM0,XMM0,0x1b *)
| 0x1c1604 => Some (5,
	Move (V_TEMP 0x169700) (Extract 127 0 (Var R_YMM0)) $;
	Move (V_TEMP 0x169900) (BinOp OP_AND (Extract 15 0 (Var (V_TEMP 0x169700))) (Word 0xffff 16)) $;
	Move (V_TEMP 0x169a00) (Extract 31 16 (Var (V_TEMP 0x169700))) $;
	Move (V_TEMP 0x169b00) (Extract 47 32 (Var (V_TEMP 0x169700))) $;
	Move (V_TEMP 0x169c00) (Extract 63 48 (Var (V_TEMP 0x169700))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x3 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x169900))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x3 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x169a00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x3 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169b00))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x3 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169c00))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00)))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x2 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x169900))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x2 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x169a00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x2 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169b00))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x2 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169c00))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00))) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x1 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x169900))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x1 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x169a00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x1 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169b00))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x1 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169c00))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00))) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x169900))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x169a00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169b00))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169c00))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00))) (Extract 47 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 127 64 (Var (V_TEMP 0x169700))) (Extract 63 0 (Var R_YMM0))))
)

(* 0x001c1609: MOVDQA XMM1,XMM0 *)
(*    1840649: MOVDQA XMM1,XMM0 *)
| 0x1c1609 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Extract 127 0 (Var R_YMM0)))
)

(* 0x001c160d: PSLLW XMM0,0x8 *)
(*    1840653: PSLLW XMM0,0x8 *)
| 0x1c160d => Some (5,
	Move (V_TEMP 0x177700) (Extract 127 0 (Var R_YMM0)) $;
	Move (V_TEMP 0x177800) (Word 0x8 64) $;
	Move (V_TEMP 0x177900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x177800)) (Word 0x10 64))) $;
	Move (V_TEMP 0x177b00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x177900))) $;
	Move (V_TEMP 0x177d00) (BinOp OP_MINUS (Word 0x0 16) (Var (V_TEMP 0x177b00))) $;
	Move (V_TEMP 0x177e00) (Extract 15 0 (Var (V_TEMP 0x177800))) $;
	Move (V_TEMP 0x178000) (BinOp OP_AND (Extract 15 0 (Var (V_TEMP 0x177700))) (Word 0xffff 16)) $;
	Move (V_TEMP 0x178100) (BinOp OP_LSHIFT (Var (V_TEMP 0x178000)) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (BinOp OP_AND (Var (V_TEMP 0x178100)) (Var (V_TEMP 0x177d00)))) $;
	Move (V_TEMP 0x178400) (BinOp OP_LSHIFT (Extract 31 16 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x178400)) (Var (V_TEMP 0x177d00))) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x178700) (BinOp OP_LSHIFT (Extract 47 32 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x178700)) (Var (V_TEMP 0x177d00))) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x178a00) (BinOp OP_LSHIFT (Extract 63 48 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x178a00)) (Var (V_TEMP 0x177d00))) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x178d00) (BinOp OP_LSHIFT (Extract 79 64 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x178d00)) (Var (V_TEMP 0x177d00))) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x179000) (BinOp OP_LSHIFT (Extract 95 80 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x179000)) (Var (V_TEMP 0x177d00))) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x179300) (BinOp OP_LSHIFT (Extract 111 96 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x179300)) (Var (V_TEMP 0x177d00))) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x179600) (BinOp OP_LSHIFT (Extract 127 112 (Var (V_TEMP 0x177700))) (Var (V_TEMP 0x177e00))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_AND (Var (V_TEMP 0x179600)) (Var (V_TEMP 0x177d00))) (Extract 111 0 (Var R_YMM0))))
)

(* 0x001c1612: PSRLW XMM1,0x8 *)
(*    1840658: PSRLW XMM1,0x8 *)
| 0x1c1612 => Some (5,
	Move R_YMM1 (Concat (Extract 255 16 (Var R_YMM1)) (BinOp OP_RSHIFT (Extract 15 0 (Var R_YMM1)) (Word 8 16))) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 31 16 (Var R_YMM1)) (Word 8 16)) (Extract 15 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 48 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 47 32 (Var R_YMM1)) (Word 8 16)) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 63 48 (Var R_YMM1)) (Word 8 16)) (Extract 47 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 80 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 79 64 (Var R_YMM1)) (Word 8 16)) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 95 80 (Var R_YMM1)) (Word 8 16)) (Extract 79 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 112 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 111 96 (Var R_YMM1)) (Word 8 16)) (Extract 95 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (BinOp OP_RSHIFT (Extract 127 112 (Var R_YMM1)) (Word 8 16)) (Extract 111 0 (Var R_YMM1))))
)

(* 0x001c1617: POR XMM1,XMM0 *)
(*    1840663: POR XMM1,XMM0 *)
| 0x1c1617 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (BinOp OP_OR (Extract 127 0 (Var R_YMM1)) (Extract 127 0 (Var R_YMM0))))
)

(* 0x001c161b: PSHUFLW XMM1,XMM1,0x1b *)
(*    1840667: PSHUFLW XMM1,XMM1,0x1b *)
| 0x1c161b => Some (5,
	Move (V_TEMP 0x169700) (Extract 127 0 (Var R_YMM1)) $;
	Move (V_TEMP 0x169900) (BinOp OP_AND (Extract 15 0 (Var (V_TEMP 0x169700))) (Word 0xffff 16)) $;
	Move (V_TEMP 0x169a00) (Extract 31 16 (Var (V_TEMP 0x169700))) $;
	Move (V_TEMP 0x169b00) (Extract 47 32 (Var (V_TEMP 0x169700))) $;
	Move (V_TEMP 0x169c00) (Extract 63 48 (Var (V_TEMP 0x169700))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x3 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x169900))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x3 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x169a00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x3 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169b00))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x3 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169c00))) $;
	Move R_YMM1 (Concat (Extract 255 16 (Var R_YMM1)) (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00)))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x2 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x169900))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x2 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x169a00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x2 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169b00))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x2 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169c00))) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Concat (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00))) (Extract 15 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x1 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x169900))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x1 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x169a00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x1 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169b00))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x1 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169c00))) $;
	Move R_YMM1 (Concat (Extract 255 48 (Var R_YMM1)) (Concat (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00))) (Extract 31 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x169900))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x169a00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169b00))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169c00))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00))) (Extract 47 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 64 (Var (V_TEMP 0x169700))) (Extract 63 0 (Var R_YMM1))))
)

(* 0x001c1620: MOVQ qword ptr [RSI + RAX*0x1 + -0x6],XMM1 *)
(*    1840672: MOVQ qword ptr [RSI + RAX*0x1 + -0x6],XMM1 *)
| 0x1c1620 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffa 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd500) (Extract 63 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001c1626: TEST CL,0x3 *)
(*    1840678: TEST CL,0x3 *)
| 0x1c1626 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x3 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1629: JZ 0x001c1684 *)
(*    1840681: JZ 0x001c1684 *)
| 0x1c1629 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1c1684 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c162b: AND RCX,-0x4 *)
(*    1840683: AND RCX,-0x4 *)
| 0x1c162b => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_AND (Var R_RCX) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c162f: NEG RCX *)
(*    1840687: NEG RCX *)
| 0x1c162f => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var R_RCX) (Word 0x0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 64) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Word 0x0 64) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Word 0x0 64) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (UnOp OP_NEG (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1632: LEA RDX,[RDX + RCX*0x2] *)
(*    1840690: LEA RDX,[RDX + RCX*0x2] *)
| 0x1c1632 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RCX) (Word 0x2 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDX) (Var (V_TEMP 0x9300))) $;
	Move R_RDX (Var (V_TEMP 0x9500))
)

(* 0x001c1636: MOVZX R8D,byte ptr [RDI + RDX*0x1 + -0x1] *)
(*    1840694: MOVZX R8D,byte ptr [RDI + RDX*0x1 + -0x1] *)
| 0x1c1636 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffff 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8)))
)

(* 0x001c163c: MOVZX ECX,byte ptr [RDI + RDX*0x1 + -0x2] *)
(*    1840700: MOVZX ECX,byte ptr [RDI + RDX*0x1 + -0x2] *)
| 0x1c163c => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffe 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001c1641: LEA RAX,[RDX + -0x2] *)
(*    1840705: LEA RAX,[RDX + -0x2] *)
| 0x1c1641 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffffe 64)) $;
	Move R_RAX (Var (V_TEMP 0x8f00))
)

(* 0x001c1645: MOV byte ptr [RSI + RDX*0x1 + -0x2],R8B *)
(*    1840709: MOV byte ptr [RSI + RDX*0x1 + -0x2],R8B *)
| 0x1c1645 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffe 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd200) (Extract 7 0 (Var R_R8)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001c164a: MOV byte ptr [RSI + RDX*0x1 + -0x1],CL *)
(*    1840714: MOV byte ptr [RSI + RDX*0x1 + -0x1],CL *)
| 0x1c164a => Some (4,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffff 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd200) (Extract 7 0 (Var R_RCX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001c164e: CMP RAX,0x1 *)
(*    1840718: CMP RAX,0x1 *)
| 0x1c164e => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0x1 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x1 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1652: JLE 0x001c1684 *)
(*    1840722: JLE 0x001c1684 *)
| 0x1c1652 => Some (2,
	Move (V_TEMP 0x25d00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x25f00) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Var (V_TEMP 0x25d00))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25f00))) (
		Jmp (Word 0x1c1684 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1654: MOVZX R8D,byte ptr [RDI + RDX*0x1 + -0x3] *)
(*    1840724: MOVZX R8D,byte ptr [RDI + RDX*0x1 + -0x3] *)
| 0x1c1654 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffd 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8)))
)

(* 0x001c165a: MOVZX ECX,byte ptr [RDI + RDX*0x1 + -0x4] *)
(*    1840730: MOVZX ECX,byte ptr [RDI + RDX*0x1 + -0x4] *)
| 0x1c165a => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffc 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001c165f: LEA RAX,[RDX + -0x4] *)
(*    1840735: LEA RAX,[RDX + -0x4] *)
| 0x1c165f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffffc 64)) $;
	Move R_RAX (Var (V_TEMP 0x8f00))
)

(* 0x001c1663: MOV byte ptr [RSI + RDX*0x1 + -0x4],R8B *)
(*    1840739: MOV byte ptr [RSI + RDX*0x1 + -0x4],R8B *)
| 0x1c1663 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffc 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd200) (Extract 7 0 (Var R_R8)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001c1668: MOV byte ptr [RSI + RDX*0x1 + -0x3],CL *)
(*    1840744: MOV byte ptr [RSI + RDX*0x1 + -0x3],CL *)
| 0x1c1668 => Some (4,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffd 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd200) (Extract 7 0 (Var R_RCX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001c166c: CMP RAX,0x1 *)
(*    1840748: CMP RAX,0x1 *)
| 0x1c166c => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0x1 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x1 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1670: JLE 0x001c1684 *)
(*    1840752: JLE 0x001c1684 *)
| 0x1c1670 => Some (2,
	Move (V_TEMP 0x25d00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x25f00) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Var (V_TEMP 0x25d00))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25f00))) (
		Jmp (Word 0x1c1684 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1672: MOVZX ECX,byte ptr [RDI + RDX*0x1 + -0x5] *)
(*    1840754: MOVZX ECX,byte ptr [RDI + RDX*0x1 + -0x5] *)
| 0x1c1672 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffb 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001c1677: MOVZX EAX,byte ptr [RDI + RDX*0x1 + -0x6] *)
(*    1840759: MOVZX EAX,byte ptr [RDI + RDX*0x1 + -0x6] *)
| 0x1c1677 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffa 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c167c: MOV byte ptr [RSI + RDX*0x1 + -0x6],CL *)
(*    1840764: MOV byte ptr [RSI + RDX*0x1 + -0x6],CL *)
| 0x1c167c => Some (4,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffa 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd200) (Extract 7 0 (Var R_RCX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001c1680: MOV byte ptr [RSI + RDX*0x1 + -0x5],AL *)
(*    1840768: MOV byte ptr [RSI + RDX*0x1 + -0x5],AL *)
| 0x1c1680 => Some (4,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffb 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd200) (Extract 7 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001c1684: POP RBX *)
(*    1840772: POP RBX *)
| 0x1c1684 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0x001c1685: POP R12 *)
(*    1840773: POP R12 *)
| 0x1c1685 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0x001c1687: POP R13 *)
(*    1840775: POP R13 *)
| 0x1c1687 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R13 (Var (V_TEMP 0xafc00))
)

(* 0x001c1689: POP R14 *)
(*    1840777: POP R14 *)
| 0x1c1689 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R14 (Var (V_TEMP 0xafc00))
)

(* 0x001c168b: POP R15 *)
(*    1840779: POP R15 *)
| 0x1c168b => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R15 (Var (V_TEMP 0xafc00))
)

(* 0x001c168d: POP RBP *)
(*    1840781: POP RBP *)
| 0x1c168d => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0x001c168e: RET *)
(*    1840782: RET *)
| 0x1c168e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c16a0: SUB RAX,0x2 *)
(*    1840800: SUB RAX,0x2 *)
| 0x1c16a0 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Word 0x2 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0x2 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0x2 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Word 0x2 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c16a4: MOVZX R8D,byte ptr [RDI + RDX*0x1 + -0x1] *)
(*    1840804: MOVZX R8D,byte ptr [RDI + RDX*0x1 + -0x1] *)
| 0x1c16a4 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffff 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8)))
)

(* 0x001c16aa: MOVZX ECX,byte ptr [RDI + RAX*0x1] *)
(*    1840810: MOVZX ECX,byte ptr [RDI + RAX*0x1] *)
| 0x1c16aa => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001c16ae: MOV RDX,RAX *)
(*    1840814: MOV RDX,RAX *)
| 0x1c16ae => Some (3,
	Move R_RDX (Var R_RAX)
)

(* 0x001c16b1: MOV byte ptr [RSI + RAX*0x1],R8B *)
(*    1840817: MOV byte ptr [RSI + RAX*0x1],R8B *)
| 0x1c16b1 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd200) (Extract 7 0 (Var R_R8)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9500)) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001c16b5: MOV byte ptr [RSI + RAX*0x1 + 0x1],CL *)
(*    1840821: MOV byte ptr [RSI + RAX*0x1 + 0x1],CL *)
| 0x1c16b5 => Some (4,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x1 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd200) (Extract 7 0 (Var R_RCX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001c16b9: TEST RAX,RAX *)
(*    1840825: TEST RAX,RAX *)
| 0x1c16b9 => Some (3,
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

(* 0x001c16bc: JNZ 0x001c16a0 *)
(*    1840828: JNZ 0x001c16a0 *)
| 0x1c16bc => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c16a0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c16be: RET *)
(*    1840830: RET *)
| 0x1c16be => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c16bf: XOR R11D,R11D *)
(*    1840831: XOR R11D,R11D *)
| 0x1c16bf => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R11 (Concat (Extract 63 32 (Var R_R11)) (BinOp OP_XOR (Extract 31 0 (Var R_R11)) (Extract 31 0 (Var R_R11)))) $;
	Move R_R11 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R11))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R11)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R11)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R11)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c16c2: JMP 0x001c15f7 *)
(*    1840834: JMP 0x001c15f7 *)
| 0x1c16c2 => Some (5,
	Jmp (Word 0x1c15f7 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx swab_amd64.
Proof. Picinae_typecheck. Qed.
