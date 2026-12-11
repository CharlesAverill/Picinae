(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: bsearch
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_bsearch_amd64 : program := fun _ a => match a with

(* 0xffffffff81620a50: PUSH R15 *)
(* 18446744071585270352: PUSH R15 *)
| 0xffffffff81620a50 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R15) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81620a52: PUSH R14 *)
(* 18446744071585270354: PUSH R14 *)
| 0xffffffff81620a52 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R14) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81620a54: PUSH R13 *)
(* 18446744071585270356: PUSH R13 *)
| 0xffffffff81620a54 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R13) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81620a56: PUSH R12 *)
(* 18446744071585270358: PUSH R12 *)
| 0xffffffff81620a56 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R12) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81620a58: PUSH RBP *)
(* 18446744071585270360: PUSH RBP *)
| 0xffffffff81620a58 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81620a59: PUSH RBX *)
(* 18446744071585270361: PUSH RBX *)
| 0xffffffff81620a59 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81620a5a: SUB RSP,0x8 *)
(* 18446744071585270362: SUB RSP,0x8 *)
| 0xffffffff81620a5a => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSP) (Word 0x8 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSP) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSP) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSP) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSP) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620a5e: MOV qword ptr [RSP],R8 *)
(* 18446744071585270366: MOV qword ptr [RSP],R8 *)
| 0xffffffff81620a5e => Some (4,
	Move (V_TEMP 0xd500) (Var R_R8) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81620a62: TEST RDX,RDX *)
(* 18446744071585270370: TEST RDX,RDX *)
| 0xffffffff81620a62 => Some (3,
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

(* 0xffffffff81620a65: JZ 0xffffffff81620ab1 *)
(* 18446744071585270373: JZ 0xffffffff81620ab1 *)
| 0xffffffff81620a65 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81620ab1 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81620a67: MOV R15,RDI *)
(* 18446744071585270375: MOV R15,RDI *)
| 0xffffffff81620a67 => Some (3,
	Move R_R15 (Var R_RDI)
)

(* 0xffffffff81620a6a: MOV R13,RSI *)
(* 18446744071585270378: MOV R13,RSI *)
| 0xffffffff81620a6a => Some (3,
	Move R_R13 (Var R_RSI)
)

(* 0xffffffff81620a6d: MOV RBX,RDX *)
(* 18446744071585270381: MOV RBX,RDX *)
| 0xffffffff81620a6d => Some (3,
	Move R_RBX (Var R_RDX)
)

(* 0xffffffff81620a70: MOV R12,RCX *)
(* 18446744071585270384: MOV R12,RCX *)
| 0xffffffff81620a70 => Some (3,
	Move R_R12 (Var R_RCX)
)

(* 0xffffffff81620a73: JMP 0xffffffff81620a85 *)
(* 18446744071585270387: JMP 0xffffffff81620a85 *)
| 0xffffffff81620a73 => Some (2,
	Jmp (Word 0xffffffff81620a85 64)
)

(* 0xffffffff81620a75: SUB RBX,0x1 *)
(* 18446744071585270389: SUB RBX,0x1 *)
| 0xffffffff81620a75 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RBX) (Word 0x1 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RBX) (Word 0x1 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RBX) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RBX (BinOp OP_MINUS (Var R_RBX) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RBX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RBX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RBX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620a79: LEA R13,[R14 + R12*0x1] *)
(* 18446744071585270393: LEA R13,[R14 + R12*0x1] *)
| 0xffffffff81620a79 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_R12) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_R14) (Var (V_TEMP 0x9300))) $;
	Move R_R13 (Var (V_TEMP 0x9500))
)

(* 0xffffffff81620a7d: SHR RBX,0x1 *)
(* 18446744071585270397: SHR RBX,0x1 *)
| 0xffffffff81620a7d => Some (3,
	Move (V_TEMP 0xe1a00) (BinOp OP_AND (Var R_RBX) (Word 0x1 64)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1a00)) (Word 0x0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RBX (BinOp OP_RSHIFT (Var R_RBX) (Word 1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RBX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RBX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RBX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620a80: TEST RBX,RBX *)
(* 18446744071585270400: TEST RBX,RBX *)
| 0xffffffff81620a80 => Some (3,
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

(* 0xffffffff81620a83: JZ 0xffffffff81620ab1 *)
(* 18446744071585270403: JZ 0xffffffff81620ab1 *)
| 0xffffffff81620a83 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81620ab1 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81620a85: MOV RBP,RBX *)
(* 18446744071585270405: MOV RBP,RBX *)
| 0xffffffff81620a85 => Some (3,
	Move R_RBP (Var R_RBX)
)

(* 0xffffffff81620a88: MOV R8,R12 *)
(* 18446744071585270408: MOV R8,R12 *)
| 0xffffffff81620a88 => Some (3,
	Move R_R8 (Var R_R12)
)

(* 0xffffffff81620a8b: MOV RAX,qword ptr [RSP] *)
(* 18446744071585270411: MOV RAX,qword ptr [RSP] *)
| 0xffffffff81620a8b => Some (4,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81620a8f: MOV RDI,R15 *)
(* 18446744071585270415: MOV RDI,R15 *)
| 0xffffffff81620a8f => Some (3,
	Move R_RDI (Var R_R15)
)

(* 0xffffffff81620a92: SHR RBP,0x1 *)
(* 18446744071585270418: SHR RBP,0x1 *)
| 0xffffffff81620a92 => Some (3,
	Move (V_TEMP 0xe1a00) (BinOp OP_AND (Var R_RBP) (Word 0x1 64)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1a00)) (Word 0x0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RBP (BinOp OP_RSHIFT (Var R_RBP) (Word 1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RBP) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RBP) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RBP) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620a95: IMUL R8,RBP *)
(* 18446744071585270421: IMUL R8,RBP *)
| 0xffffffff81620a95 => Some (4,
	Move (V_TEMP 0x96800) (Cast CAST_SIGNED 128 (Var R_R8)) $;
	Move (V_TEMP 0x96900) (Cast CAST_SIGNED 128 (Var R_RBP)) $;
	Move (V_TEMP 0x96b00) (BinOp OP_TIMES (Var (V_TEMP 0x96800)) (Var (V_TEMP 0x96900))) $;
	Move R_R8 (BinOp OP_TIMES (Var R_R8) (Var R_RBP)) $;
	Move (V_TEMP 0x96e00) (Extract 127 64 (Var (V_TEMP 0x96b00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 128 (Var R_R8)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x96b00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF)))
)

(* 0xffffffff81620a99: LEA R14,[R13 + R8*0x1] *)
(* 18446744071585270425: LEA R14,[R13 + R8*0x1] *)
| 0xffffffff81620a99 => Some (5,
	Move (V_TEMP 0xa200) (BinOp OP_TIMES (Var R_R8) (Word 0x1 64)) $;
	Move (V_TEMP 0xa400) (BinOp OP_PLUS (Var R_R13) (Var (V_TEMP 0xa200))) $;
	Move R_R14 (Var (V_TEMP 0xa400))
)

(* 0xffffffff81620a9e: MOV RSI,R14 *)
(* 18446744071585270430: MOV RSI,R14 *)
| 0xffffffff81620a9e => Some (3,
	Move R_RSI (Var R_R14)
)

(* 0xffffffff81620aa1: CALL RAX *)
(* 18446744071585270433: CALL RAX *)
| 0xffffffff81620aa1 => Some (2,
	Move (V_TEMP 0x79600) (Var R_RAX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff81620aa3 64) LittleE 8) $;
	Jmp (Var (V_TEMP 0x79600))
)

(* 0xffffffff81620aa3: TEST EAX,EAX *)
(* 18446744071585270435: TEST EAX,EAX *)
| 0xffffffff81620aa3 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620aa5: JZ 0xffffffff81620ab4 *)
(* 18446744071585270437: JZ 0xffffffff81620ab4 *)
| 0xffffffff81620aa5 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81620ab4 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81620aa7: JG 0xffffffff81620a75 *)
(* 18446744071585270439: JG 0xffffffff81620a75 *)
| 0xffffffff81620aa7 => Some (2,
	Move (V_TEMP 0x26000) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	Move (V_TEMP 0x26100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x26300) (BinOp OP_AND (Var (V_TEMP 0x26000)) (Var (V_TEMP 0x26100))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x26300))) (
		Jmp (Word 0xffffffff81620a75 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81620aa9: MOV RBX,RBP *)
(* 18446744071585270441: MOV RBX,RBP *)
| 0xffffffff81620aa9 => Some (3,
	Move R_RBX (Var R_RBP)
)

(* 0xffffffff81620aac: TEST RBX,RBX *)
(* 18446744071585270444: TEST RBX,RBX *)
| 0xffffffff81620aac => Some (3,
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

(* 0xffffffff81620aaf: JNZ 0xffffffff81620a85 *)
(* 18446744071585270447: JNZ 0xffffffff81620a85 *)
| 0xffffffff81620aaf => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81620a85 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81620ab1: XOR R14D,R14D *)
(* 18446744071585270449: XOR R14D,R14D *)
| 0xffffffff81620ab1 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R14 (Concat (Extract 63 32 (Var R_R14)) (BinOp OP_XOR (Extract 31 0 (Var R_R14)) (Extract 31 0 (Var R_R14)))) $;
	Move R_R14 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R14))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R14)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R14)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R14)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620ab4: ADD RSP,0x8 *)
(* 18446744071585270452: ADD RSP,0x8 *)
| 0xffffffff81620ab4 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) (Var R_RSP)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSP) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSP) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSP) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSP) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSP) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620ab8: MOV RAX,R14 *)
(* 18446744071585270456: MOV RAX,R14 *)
| 0xffffffff81620ab8 => Some (3,
	Move R_RAX (Var R_R14)
)

(* 0xffffffff81620abb: POP RBX *)
(* 18446744071585270459: POP RBX *)
| 0xffffffff81620abb => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81620abc: POP RBP *)
(* 18446744071585270460: POP RBP *)
| 0xffffffff81620abc => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81620abd: POP R12 *)
(* 18446744071585270461: POP R12 *)
| 0xffffffff81620abd => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81620abf: POP R13 *)
(* 18446744071585270463: POP R13 *)
| 0xffffffff81620abf => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R13 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81620ac1: POP R14 *)
(* 18446744071585270465: POP R14 *)
| 0xffffffff81620ac1 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R14 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81620ac3: POP R15 *)
(* 18446744071585270467: POP R15 *)
| 0xffffffff81620ac3 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R15 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81620ac5: RET *)
(* 18446744071585270469: RET *)
| 0xffffffff81620ac5 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_bsearch_amd64.
Proof. Picinae_typecheck. Qed.
