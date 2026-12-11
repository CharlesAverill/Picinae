(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: _find_last_bit
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk__find_last_bit_amd64 : program := fun _ a => match a with

(* 0xffffffff81620e70: MOV RAX,RSI *)
(* 18446744071585271408: MOV RAX,RSI *)
| 0xffffffff81620e70 => Some (3,
	Move R_RAX (Var R_RSI)
)

(* 0xffffffff81620e73: TEST RSI,RSI *)
(* 18446744071585271411: TEST RSI,RSI *)
| 0xffffffff81620e73 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RSI) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620e76: JZ 0xffffffff81620eb7 *)
(* 18446744071585271414: JZ 0xffffffff81620eb7 *)
| 0xffffffff81620e76 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81620eb7 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81620e78: MOV ECX,ESI *)
(* 18446744071585271416: MOV ECX,ESI *)
| 0xffffffff81620e78 => Some (2,
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var R_RSI))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81620e7a: MOV RDX,-0x1 *)
(* 18446744071585271418: MOV RDX,-0x1 *)
| 0xffffffff81620e7a => Some (7,
	Move R_RDX (Word 0xffffffffffffffff 64)
)

(* 0xffffffff81620e81: NEG ECX *)
(* 18446744071585271425: NEG ECX *)
| 0xffffffff81620e81 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 32) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Word 0x0 32) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Word 0x0 32) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (UnOp OP_NEG (Extract 31 0 (Var R_RCX)))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81620e83: SHR RDX,CL *)
(* 18446744071585271427: SHR RDX,CL *)
| 0xffffffff81620e83 => Some (3,
	Move (V_TEMP 0xe1e00) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x3f 8)) $;
	Move (V_TEMP 0xe1f00) (Var R_RDX) $;
	Move R_RDX (BinOp OP_RSHIFT (Var R_RDX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xe1e00)))) $;
	Move (V_TEMP 0x5ed00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1e00)) (Word 0x0 8))) $;
	Move (V_TEMP 0x5ee00) (BinOp OP_MINUS (Var (V_TEMP 0xe1e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x5ef00) (BinOp OP_RSHIFT (Var (V_TEMP 0xe1f00)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5ee00)))) $;
	Move (V_TEMP 0x5f000) (BinOp OP_AND (Var (V_TEMP 0x5ef00)) (Word 0x1 64)) $;
	Move (V_TEMP 0x5f200) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5f000)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5f300) (BinOp OP_XOR (Var (V_TEMP 0x5ed00)) (Word 1 8)) $;
	Move (V_TEMP 0x5f400) (BinOp OP_AND (Var (V_TEMP 0x5f300)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5f500) (BinOp OP_AND (Var (V_TEMP 0x5ed00)) (Var (V_TEMP 0x5f200))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5f400)) (Var (V_TEMP 0x5f500)))) $;
	Move (V_TEMP 0x5f800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe1e00)) (Word 0x1 8))) $;
	Move (V_TEMP 0x5fa00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe1f00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5fb00) (BinOp OP_XOR (Var (V_TEMP 0x5f800)) (Word 1 8)) $;
	Move (V_TEMP 0x5fc00) (BinOp OP_AND (Var (V_TEMP 0x5fb00)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5fd00) (BinOp OP_AND (Var (V_TEMP 0x5f800)) (Var (V_TEMP 0x5fa00))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5fc00)) (Var (V_TEMP 0x5fd00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1e00)) (Word 0x0 8))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0xffffffff81620e86: MOV RCX,RDX *)
(* 18446744071585271430: MOV RCX,RDX *)
| 0xffffffff81620e86 => Some (3,
	Move R_RCX (Var R_RDX)
)

(* 0xffffffff81620e89: LEA RDX,[RSI + -0x1] *)
(* 18446744071585271433: LEA RDX,[RSI + -0x1] *)
| 0xffffffff81620e89 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0xffffffffffffffff 64)) $;
	Move R_RDX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81620e8d: SHR RDX,0x6 *)
(* 18446744071585271437: SHR RDX,0x6 *)
| 0xffffffff81620e8d => Some (4,
	Move (V_TEMP 0xe2200) (BinOp OP_AND (Word 0x6 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xe2300) (Var R_RDX) $;
	Move R_RDX (BinOp OP_RSHIFT (Var R_RDX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xe2200)))) $;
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
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0xffffffff81620e91: JMP 0xffffffff81620ea4 *)
(* 18446744071585271441: JMP 0xffffffff81620ea4 *)
| 0xffffffff81620e91 => Some (2,
	Jmp (Word 0xffffffff81620ea4 64)
)

(* 0xffffffff81620e93: SUB RDX,0x1 *)
(* 18446744071585271443: SUB RDX,0x1 *)
| 0xffffffff81620e93 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Word 0x1 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x1 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620e97: MOV RCX,-0x1 *)
(* 18446744071585271447: MOV RCX,-0x1 *)
| 0xffffffff81620e97 => Some (7,
	Move R_RCX (Word 0xffffffffffffffff 64)
)

(* 0xffffffff81620e9e: CMP RDX,-0x1 *)
(* 18446744071585271454: CMP RDX,-0x1 *)
| 0xffffffff81620e9e => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0xffffffffffffffff 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xffffffffffffffff 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xffffffffffffffff 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffff 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xffffffffffffffff 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620ea2: JZ 0xffffffff81620eb7 *)
(* 18446744071585271458: JZ 0xffffffff81620eb7 *)
| 0xffffffff81620ea2 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81620eb7 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81620ea4: AND RCX,qword ptr [RDI + RDX*0x8] *)
(* 18446744071585271460: AND RCX,qword ptr [RDI + RDX*0x8] *)
| 0xffffffff81620ea4 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x8 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 8) $;
	Move R_RCX (BinOp OP_AND (Var R_RCX) (Var (V_TEMP 0x23e00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81620ea8: JZ 0xffffffff81620e93 *)
(* 18446744071585271464: JZ 0xffffffff81620e93 *)
| 0xffffffff81620ea8 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81620e93 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81620eaa: SHL RDX,0x6 *)
(* 18446744071585271466: SHL RDX,0x6 *)
| 0xffffffff81620eaa => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x6 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RDX) $;
	Move R_RDX (BinOp OP_LSHIFT (Var R_RDX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0xffffffff81620eae: BSR RCX,RCX *)
(* 18446744071585271470: BSR RCX,RCX *)
| 0xffffffff81620eae => Some (4,
	Move (V_TEMP 0x69c00) (Word 0x3f 64) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x69e00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x69e00))) (
		Move R_RCX (Var (V_TEMP 0x69c00))
	) (* else *) (
		Rep (Word 65 64) (
				Move (V_TEMP 0x69c00) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_RSHIFT (Var R_RCX) (Var (V_TEMP 0x69c00)))) (Word 0x0 64))))) (Var (V_TEMP 0x69c00)) (BinOp OP_MINUS (Var (V_TEMP 0x69c00)) (Word 0x1 64)))
			) $;
		Move R_RCX (Var (V_TEMP 0x69c00))
	)
)

(* 0xffffffff81620eb2: LEA RAX,[RDX + RCX*0x1] *)
(* 18446744071585271474: LEA RAX,[RDX + RCX*0x1] *)
| 0xffffffff81620eb2 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDX) (Var (V_TEMP 0x9300))) $;
	Move R_RAX (Var (V_TEMP 0x9500))
)

(* 0xffffffff81620eb6: RET *)
(* 18446744071585271478: RET *)
| 0xffffffff81620eb6 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81620eb7: RET *)
(* 18446744071585271479: RET *)
| 0xffffffff81620eb7 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk__find_last_bit_amd64.
Proof. Picinae_typecheck. Qed.
