(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: __bitmap_shift_right
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk___bitmap_shift_right_amd64 : program := fun _ a => match a with

(* 0xffffffff816188d0: MOV R11D,ECX *)
(* 18446744071585237200: MOV R11D,ECX *)
| 0xffffffff816188d0 => Some (3,
	Move R_R11 (Concat (Extract 63 32 (Var R_R11)) (Extract 31 0 (Var R_RCX))) $;
	Move R_R11 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R11)))
)

(* 0xffffffff816188d3: PUSH R15 *)
(* 18446744071585237203: PUSH R15 *)
| 0xffffffff816188d3 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R15) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff816188d5: MOV R9D,EDX *)
(* 18446744071585237205: MOV R9D,EDX *)
| 0xffffffff816188d5 => Some (3,
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (Extract 31 0 (Var R_RDX))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9)))
)

(* 0xffffffff816188d8: NEG ECX *)
(* 18446744071585237208: NEG ECX *)
| 0xffffffff816188d8 => Some (2,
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

(* 0xffffffff816188da: PUSH R14 *)
(* 18446744071585237210: PUSH R14 *)
| 0xffffffff816188da => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R14) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff816188dc: ADD R11,0x3f *)
(* 18446744071585237212: ADD R11,0x3f *)
| 0xffffffff816188dc => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_R11) (Word 0x3f 64)) (Var R_R11)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R11) (Word 0x3f 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R11) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R11) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x3f 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R11 (BinOp OP_PLUS (Var R_R11) (Word 0x3f 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R11) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R11) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R11) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816188e0: MOV R10,-0x1 *)
(* 18446744071585237216: MOV R10,-0x1 *)
| 0xffffffff816188e0 => Some (7,
	Move R_R10 (Word 0xffffffffffffffff 64)
)

(* 0xffffffff816188e7: AND R9D,0x3f *)
(* 18446744071585237223: AND R9D,0x3f *)
| 0xffffffff816188e7 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0x3f 32))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R9)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R9)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816188eb: PUSH R13 *)
(* 18446744071585237227: PUSH R13 *)
| 0xffffffff816188eb => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R13) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff816188ed: SHR R11,0x6 *)
(* 18446744071585237229: SHR R11,0x6 *)
| 0xffffffff816188ed => Some (4,
	Move (V_TEMP 0xe2200) (BinOp OP_AND (Word 0x6 32) (Word 0x3f 32)) $;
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

(* 0xffffffff816188f1: MOV R13D,EDX *)
(* 18446744071585237233: MOV R13D,EDX *)
| 0xffffffff816188f1 => Some (3,
	Move R_R13 (Concat (Extract 63 32 (Var R_R13)) (Extract 31 0 (Var R_RDX))) $;
	Move R_R13 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R13)))
)

(* 0xffffffff816188f4: SHR R10,CL *)
(* 18446744071585237236: SHR R10,CL *)
| 0xffffffff816188f4 => Some (3,
	Move (V_TEMP 0xe1e00) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x3f 8)) $;
	Move (V_TEMP 0xe1f00) (Var R_R10) $;
	Move R_R10 (BinOp OP_RSHIFT (Var R_R10) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xe1e00)))) $;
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
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R10) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R10) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0xffffffff816188f7: SHR R13D,0x6 *)
(* 18446744071585237239: SHR R13D,0x6 *)
| 0xffffffff816188f7 => Some (4,
	Move (V_TEMP 0xe1700) (BinOp OP_AND (Word 0x6 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xe1800) (Extract 31 0 (Var R_R13)) $;
	Move R_R13 (Concat (Extract 63 32 (Var R_R13)) (BinOp OP_RSHIFT (Extract 31 0 (Var R_R13)) (Var (V_TEMP 0xe1700)))) $;
	Move R_R13 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R13))) $;
	Move (V_TEMP 0x5ed00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5ee00) (BinOp OP_MINUS (Var (V_TEMP 0xe1700)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5ef00) (BinOp OP_RSHIFT (Var (V_TEMP 0xe1800)) (Var (V_TEMP 0x5ee00))) $;
	Move (V_TEMP 0x5f000) (BinOp OP_AND (Var (V_TEMP 0x5ef00)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5f200) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5f000)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5f300) (BinOp OP_XOR (Var (V_TEMP 0x5ed00)) (Word 1 8)) $;
	Move (V_TEMP 0x5f400) (BinOp OP_AND (Var (V_TEMP 0x5f300)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5f500) (BinOp OP_AND (Var (V_TEMP 0x5ed00)) (Var (V_TEMP 0x5f200))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5f400)) (Var (V_TEMP 0x5f500)))) $;
	Move (V_TEMP 0x5f800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe1700)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5fa00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe1800)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5fb00) (BinOp OP_XOR (Var (V_TEMP 0x5f800)) (Word 1 8)) $;
	Move (V_TEMP 0x5fc00) (BinOp OP_AND (Var (V_TEMP 0x5fb00)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5fd00) (BinOp OP_AND (Var (V_TEMP 0x5f800)) (Var (V_TEMP 0x5fa00))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5fc00)) (Var (V_TEMP 0x5fd00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R13)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R13)) (Word 0x0 32))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Extract 31 0 (Var R_R13)) (Word 0xff 32)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0xffffffff816188fb: PUSH R12 *)
(* 18446744071585237243: PUSH R12 *)
| 0xffffffff816188fb => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R12) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff816188fd: MOV R12,RDI *)
(* 18446744071585237245: MOV R12,RDI *)
| 0xffffffff816188fd => Some (3,
	Move R_R12 (Var R_RDI)
)

(* 0xffffffff81618900: PUSH RBP *)
(* 18446744071585237248: PUSH RBP *)
| 0xffffffff81618900 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81618901: PUSH RBX *)
(* 18446744071585237249: PUSH RBX *)
| 0xffffffff81618901 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81618902: MOV EBX,EDX *)
(* 18446744071585237250: MOV EBX,EDX *)
| 0xffffffff81618902 => Some (2,
	Move R_RBX (Concat (Extract 63 32 (Var R_RBX)) (Extract 31 0 (Var R_RDX))) $;
	Move R_RBX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RBX)))
)

(* 0xffffffff81618904: CMP R11D,R13D *)
(* 18446744071585237252: CMP R11D,R13D *)
| 0xffffffff81618904 => Some (3,
	Move (V_TEMP 0x7dd00) (Extract 31 0 (Var R_R11)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R13))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7dd00)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R13))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R13))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R13)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7df00) (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R13))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7df00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618907: JBE 0xffffffff81618977 *)
(* 18446744071585237255: JBE 0xffffffff81618977 *)
| 0xffffffff81618907 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0xffffffff81618977 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81618909: MOV ECX,R13D *)
(* 18446744071585237257: MOV ECX,R13D *)
| 0xffffffff81618909 => Some (3,
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var R_R13))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff8161890c: MOV EBP,0x40 *)
(* 18446744071585237260: MOV EBP,0x40 *)
| 0xffffffff8161890c => Some (5,
	Move R_RBP (Word 0x40 64)
)

(* 0xffffffff81618911: LEA R14D,[R11 + -0x1] *)
(* 18446744071585237265: LEA R14D,[R11 + -0x1] *)
| 0xffffffff81618911 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R11) (Word 0xffffffffffffffff 64)) $;
	Move R_R14 (Concat (Extract 63 32 (Var R_R14)) (Extract 31 0 (Var (V_TEMP 0x8f00)))) $;
	Move R_R14 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R14)))
)

(* 0xffffffff81618915: MOV R8D,R11D *)
(* 18446744071585237269: MOV R8D,R11D *)
| 0xffffffff81618915 => Some (3,
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (Extract 31 0 (Var R_R11))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8)))
)

(* 0xffffffff81618918: LEA EDX,[R13 + 0x1] *)
(* 18446744071585237272: LEA EDX,[R13 + 0x1] *)
| 0xffffffff81618918 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R13) (Word 0x1 64)) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Extract 31 0 (Var (V_TEMP 0x8f00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff8161891c: LEA RSI,[RSI + RCX*0x8] *)
(* 18446744071585237276: LEA RSI,[RSI + RCX*0x8] *)
| 0xffffffff8161891c => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move R_RSI (Var (V_TEMP 0x9500))
)

(* 0xffffffff81618920: SUB EBP,R9D *)
(* 18446744071585237280: SUB EBP,R9D *)
| 0xffffffff81618920 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RBP)) (Extract 31 0 (Var R_R9))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RBP)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RBP)) (Extract 31 0 (Var R_R9))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RBP)) (Extract 31 0 (Var R_R9))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R9)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RBP (Concat (Extract 63 32 (Var R_RBP)) (BinOp OP_MINUS (Extract 31 0 (Var R_RBP)) (Extract 31 0 (Var R_R9)))) $;
	Move R_RBP (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RBP))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RBP)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RBP)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RBP)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618923: JMP 0xffffffff81618927 *)
(* 18446744071585237283: JMP 0xffffffff81618927 *)
| 0xffffffff81618923 => Some (2,
	Jmp (Word 0xffffffff81618927 64)
)

(* 0xffffffff81618925: MOV EDX,EAX *)
(* 18446744071585237285: MOV EDX,EAX *)
| 0xffffffff81618925 => Some (2,
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff81618927: XOR R15D,R15D *)
(* 18446744071585237287: XOR R15D,R15D *)
| 0xffffffff81618927 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R15 (Concat (Extract 63 32 (Var R_R15)) (BinOp OP_XOR (Extract 31 0 (Var R_R15)) (Extract 31 0 (Var R_R15)))) $;
	Move R_R15 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R15))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R15)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R15)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R15)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161892a: TEST R9D,R9D *)
(* 18446744071585237290: TEST R9D,R9D *)
| 0xffffffff8161892a => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Extract 31 0 (Var R_R9))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161892d: JZ 0xffffffff8161894a *)
(* 18446744071585237293: JZ 0xffffffff8161894a *)
| 0xffffffff8161892d => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff8161894a 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff8161892f: CMP R8D,EDX *)
(* 18446744071585237295: CMP R8D,EDX *)
| 0xffffffff8161892f => Some (3,
	Move (V_TEMP 0x7dd00) (Extract 31 0 (Var R_R8)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7dd00)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7df00) (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7df00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618932: JBE 0xffffffff8161894a *)
(* 18446744071585237298: JBE 0xffffffff8161894a *)
| 0xffffffff81618932 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0xffffffff8161894a 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81618934: MOV R15,qword ptr [RSI + 0x8] *)
(* 18446744071585237300: MOV R15,qword ptr [RSI + 0x8] *)
| 0xffffffff81618934 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_R15 (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81618938: MOV ECX,EBP *)
(* 18446744071585237304: MOV ECX,EBP *)
| 0xffffffff81618938 => Some (2,
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var R_RBP))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff8161893a: MOV RAX,R15 *)
(* 18446744071585237306: MOV RAX,R15 *)
| 0xffffffff8161893a => Some (3,
	Move R_RAX (Var R_R15)
)

(* 0xffffffff8161893d: AND RAX,R10 *)
(* 18446744071585237309: AND RAX,R10 *)
| 0xffffffff8161893d => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_AND (Var R_RAX) (Var R_R10)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618940: CMP EDX,R14D *)
(* 18446744071585237312: CMP EDX,R14D *)
| 0xffffffff81618940 => Some (3,
	Move (V_TEMP 0x7dd00) (Extract 31 0 (Var R_RDX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R14))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7dd00)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R14))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R14))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R14)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7df00) (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R14))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7df00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618943: CMOVZ R15,RAX *)
(* 18446744071585237315: CMOVZ R15,RAX *)
| 0xffffffff81618943 => Some (4,
	Move (V_TEMP 0x7b800) (Var R_RAX) $;
	Move (V_TEMP 0x7b900) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x7b900))) (
		Jmp (Word 0xffffffff81618947 64)
	) (* else *) (
		Nop
	) $;
	Move R_R15 (Var (V_TEMP 0x7b800))
)

(* 0xffffffff81618947: SHL R15,CL *)
(* 18446744071585237319: SHL R15,CL *)
| 0xffffffff81618947 => Some (3,
	Move (V_TEMP 0xd9f00) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x3f 8)) $;
	Move (V_TEMP 0xda000) (Var R_R15) $;
	Move R_R15 (BinOp OP_LSHIFT (Var R_R15) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd9f00)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd9f00)) (Word 0x0 8))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xd9f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd9f00)) (Word 0x1 8))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R15) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd9f00)) (Word 0x0 8))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R15) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R15) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_R15) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0xffffffff8161894a: MOV RAX,qword ptr [RSI] *)
(* 18446744071585237322: MOV RAX,qword ptr [RSI] *)
| 0xffffffff8161894a => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff8161894d: MOV RCX,RAX *)
(* 18446744071585237325: MOV RCX,RAX *)
| 0xffffffff8161894d => Some (3,
	Move R_RCX (Var R_RAX)
)

(* 0xffffffff81618950: AND RCX,R10 *)
(* 18446744071585237328: AND RCX,R10 *)
| 0xffffffff81618950 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_AND (Var R_RCX) (Var R_R10)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618953: CMP R8D,EDX *)
(* 18446744071585237331: CMP R8D,EDX *)
| 0xffffffff81618953 => Some (3,
	Move (V_TEMP 0x7dd00) (Extract 31 0 (Var R_R8)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7dd00)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7df00) (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7df00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618956: CMOVZ RAX,RCX *)
(* 18446744071585237334: CMOVZ RAX,RCX *)
| 0xffffffff81618956 => Some (4,
	Move (V_TEMP 0x7b800) (Var R_RCX) $;
	Move (V_TEMP 0x7b900) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x7b900))) (
		Jmp (Word 0xffffffff8161895a 64)
	) (* else *) (
		Nop
	) $;
	Move R_RAX (Var (V_TEMP 0x7b800))
)

(* 0xffffffff8161895a: MOV ECX,R9D *)
(* 18446744071585237338: MOV ECX,R9D *)
| 0xffffffff8161895a => Some (3,
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var R_R9))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff8161895d: ADD RDI,0x8 *)
(* 18446744071585237341: ADD RDI,0x8 *)
| 0xffffffff8161895d => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618961: ADD RSI,0x8 *)
(* 18446744071585237345: ADD RSI,0x8 *)
| 0xffffffff81618961 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618965: SHR RAX,CL *)
(* 18446744071585237349: SHR RAX,CL *)
| 0xffffffff81618965 => Some (3,
	Move (V_TEMP 0xe1e00) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x3f 8)) $;
	Move (V_TEMP 0xe1f00) (Var R_RAX) $;
	Move R_RAX (BinOp OP_RSHIFT (Var R_RAX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xe1e00)))) $;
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
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0xffffffff81618968: OR RAX,R15 *)
(* 18446744071585237352: OR RAX,R15 *)
| 0xffffffff81618968 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_OR (Var R_RAX) (Var R_R15)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161896b: MOV qword ptr [RDI + -0x8],RAX *)
(* 18446744071585237355: MOV qword ptr [RDI + -0x8],RAX *)
| 0xffffffff8161896b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0xfffffffffffffff8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff8161896f: LEA EAX,[RDX + 0x1] *)
(* 18446744071585237359: LEA EAX,[RDX + 0x1] *)
| 0xffffffff8161896f => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var (V_TEMP 0x8f00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81618972: CMP R8D,EDX *)
(* 18446744071585237362: CMP R8D,EDX *)
| 0xffffffff81618972 => Some (3,
	Move (V_TEMP 0x7dd00) (Extract 31 0 (Var R_R8)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7dd00)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7df00) (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7df00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618975: JNZ 0xffffffff81618925 *)
(* 18446744071585237365: JNZ 0xffffffff81618925 *)
| 0xffffffff81618975 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81618925 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81618977: CMP EBX,0x3f *)
(* 18446744071585237367: CMP EBX,0x3f *)
| 0xffffffff81618977 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RBX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x3f 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x3f 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x3f 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x3f 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x3f 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161897a: JA 0xffffffff81618987 *)
(* 18446744071585237370: JA 0xffffffff81618987 *)
| 0xffffffff8161897a => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0xffffffff81618987 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff8161897c: POP RBX *)
(* 18446744071585237372: POP RBX *)
| 0xffffffff8161897c => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161897d: POP RBP *)
(* 18446744071585237373: POP RBP *)
| 0xffffffff8161897d => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161897e: POP R12 *)
(* 18446744071585237374: POP R12 *)
| 0xffffffff8161897e => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81618980: POP R13 *)
(* 18446744071585237376: POP R13 *)
| 0xffffffff81618980 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R13 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81618982: POP R14 *)
(* 18446744071585237378: POP R14 *)
| 0xffffffff81618982 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R14 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81618984: POP R15 *)
(* 18446744071585237380: POP R15 *)
| 0xffffffff81618984 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R15 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81618986: RET *)
(* 18446744071585237382: RET *)
| 0xffffffff81618986 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81618987: MOV EDX,R13D *)
(* 18446744071585237383: MOV EDX,R13D *)
| 0xffffffff81618987 => Some (3,
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Extract 31 0 (Var R_R13))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff8161898a: SUB R11D,R13D *)
(* 18446744071585237386: SUB R11D,R13D *)
| 0xffffffff8161898a => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_R11)) (Extract 31 0 (Var R_R13))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R11)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_R11)) (Extract 31 0 (Var R_R13))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_R11)) (Extract 31 0 (Var R_R13))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R13)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R11 (Concat (Extract 63 32 (Var R_R11)) (BinOp OP_MINUS (Extract 31 0 (Var R_R11)) (Extract 31 0 (Var R_R13)))) $;
	Move R_R11 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R11))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R11)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R11)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R11)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161898d: POP RBX *)
(* 18446744071585237389: POP RBX *)
| 0xffffffff8161898d => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161898e: XOR ESI,ESI *)
(* 18446744071585237390: XOR ESI,ESI *)
| 0xffffffff8161898e => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (BinOp OP_XOR (Extract 31 0 (Var R_RSI)) (Extract 31 0 (Var R_RSI)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618990: POP RBP *)
(* 18446744071585237392: POP RBP *)
| 0xffffffff81618990 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81618991: LEA RDI,[R12 + R11*0x8] *)
(* 18446744071585237393: LEA RDI,[R12 + R11*0x8] *)
| 0xffffffff81618991 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_R11) (Word 0x8 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_R12) (Var (V_TEMP 0x9300))) $;
	Move R_RDI (Var (V_TEMP 0x9500))
)

(* 0xffffffff81618995: SHL RDX,0x3 *)
(* 18446744071585237397: SHL RDX,0x3 *)
| 0xffffffff81618995 => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x3 32) (Word 0x3f 32)) $;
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

(* 0xffffffff81618999: POP R12 *)
(* 18446744071585237401: POP R12 *)
| 0xffffffff81618999 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161899b: POP R13 *)
(* 18446744071585237403: POP R13 *)
| 0xffffffff8161899b => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R13 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161899d: POP R14 *)
(* 18446744071585237405: POP R14 *)
| 0xffffffff8161899d => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R14 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161899f: POP R15 *)
(* 18446744071585237407: POP R15 *)
| 0xffffffff8161899f => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R15 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816189a1: JMP 0xffffffff81ed6e90 *)
(* 18446744071585237409: JMP 0xffffffff81ed6e90 *)
| 0xffffffff816189a1 => Some (5,
	Jmp (Word 0xffffffff81ed6e90 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx lk___bitmap_shift_right_amd64.
Proof. Picinae_typecheck. Qed.
