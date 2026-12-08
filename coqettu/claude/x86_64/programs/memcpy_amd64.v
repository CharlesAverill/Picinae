(* lifted with the private overlay tools/lifter/pcode2coq_private.py *)
(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: memcpy
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition memcpy_amd64 : program := fun _ a => match a with

(* 0x00123a40: MOV R8,RDI *)
(*    1194560: MOV R8,RDI *)
| 0x123a40 => Some (3,
	Move R_R8 (Var R_RDI)
)

(* 0x00123a43: MOV R9,RDX *)
(*    1194563: MOV R9,RDX *)
| 0x123a43 => Some (3,
	Move R_R9 (Var R_RDX)
)

(* 0x00123a46: JMP 0x00123a65 *)
(*    1194566: JMP 0x00123a65 *)
| 0x123a46 => Some (2,
	Jmp (Word 0x123a65 64)
)

(* 0x00123a60: MOVSB RDI,RSI *)
(*    1194592: MOVSB RDI,RSI *)
| 0x123a60 => Some (1,
	Move (V_TEMP 0x11180) (Var R_RDI) $;
	Move (V_TEMP 0x11200) (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0x11280) (Cast CAST_UNSIGNED 64 (Var R_DF)) $;
	Move (V_TEMP 0x11300) (BinOp OP_TIMES (Word 0x2 64) (Var (V_TEMP 0x11280))) $;
	Move R_RDI (BinOp OP_MINUS (Var (V_TEMP 0x11200)) (Var (V_TEMP 0x11300))) $;
	Move (V_TEMP 0x10580) (Var R_RSI) $;
	Move (V_TEMP 0x10600) (BinOp OP_PLUS (Var R_RSI) (Word 0x1 64)) $;
	Move (V_TEMP 0x10680) (Cast CAST_UNSIGNED 64 (Var R_DF)) $;
	Move (V_TEMP 0x10700) (BinOp OP_TIMES (Word 0x2 64) (Var (V_TEMP 0x10680))) $;
	Move R_RSI (BinOp OP_MINUS (Var (V_TEMP 0x10600)) (Var (V_TEMP 0x10700))) $;
	Move (V_TEMP 0x10800) (Load (Var V_MEM64) (Var (V_TEMP 0x10580)) LittleE 1) $;
	Move (V_TEMP 0x11400) (Var (V_TEMP 0x10800)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x11180)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0x11400))) LittleE 1)
)

(* 0x00123a61: SUB R9,0x1 *)
(*    1194593: SUB R9,0x1 *)
| 0x123a61 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_R9) (Word 0x1 64))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R9) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R9) (Word 0x1 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R9) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R9 (BinOp OP_MINUS (Var R_R9) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R9) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R9) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_R9) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123a65: MOV RAX,RSI *)
(*    1194597: MOV RAX,RSI *)
| 0x123a65 => Some (3,
	Move R_RAX (Var R_RSI)
)

(* 0x00123a68: TEST SIL,0x3 *)
(*    1194600: TEST SIL,0x3 *)
| 0x123a68 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x6fb80) (BinOp OP_AND (Extract 7 0 (Var R_RSI)) (Word 0x3 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x6fb80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123a6c: JZ 0x00123abc *)
(*    1194604: JZ 0x00123abc *)
| 0x123a6c => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123abc 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123a6e: TEST R9,R9 *)
(*    1194606: TEST R9,R9 *)
| 0x123a6e => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x70280) (BinOp OP_AND (Var R_R9) (Var R_R9)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x70280)) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x70280)) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x70280)) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123a71: JNZ 0x00123a60 *)
(*    1194609: JNZ 0x00123a60 *)
| 0x123a71 => Some (2,
	Move (V_TEMP 0x12780) (UnOp OP_NOT (Var R_ZF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x12780))) (
		Jmp (Word 0x123a60 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123a73: MOV RCX,RDI *)
(*    1194611: MOV RCX,RDI *)
| 0x123a73 => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x00123a76: TEST DIL,0x3 *)
(*    1194614: TEST DIL,0x3 *)
| 0x123a76 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x6fb80) (BinOp OP_AND (Extract 7 0 (Var R_RDI)) (Word 0x3 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x6fb80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123a7a: JZ 0x00123b20 *)
(*    1194618: JZ 0x00123b20 *)
| 0x123a7a => Some (6,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123b20 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123a80: TEST R9B,0x4 *)
(*    1194624: TEST R9B,0x4 *)
| 0x123a80 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x6fb80) (BinOp OP_AND (Extract 7 0 (Var R_R9)) (Word 0x4 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x6fb80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123a84: JZ 0x00123a93 *)
(*    1194628: JZ 0x00123a93 *)
| 0x123a84 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123a93 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123a86: MOV EAX,dword ptr [RSI] *)
(*    1194630: MOV EAX,dword ptr [RSI] *)
| 0x123a86 => Some (2,
	Move (V_TEMP 0x11e80) (Load (Var V_MEM64) (Var R_RSI) LittleE 4) $;
	Move R_RAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x11e80))) (Word 0 64)) (BinOp OP_AND (Var R_RAX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00123a88: ADD RDI,0x4 *)
(*    1194632: ADD RDI,0x4 *)
| 0x123a88 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x4 64)) (Var R_RDI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x4 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x4 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123a8c: ADD RSI,0x4 *)
(*    1194636: ADD RSI,0x4 *)
| 0x123a8c => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x4 64)) (Var R_RSI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x4 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x4 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123a90: MOV dword ptr [RDI + -0x4],EAX *)
(*    1194640: MOV dword ptr [RDI + -0x4],EAX *)
| 0x123a90 => Some (3,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDI) (Word 0xfffffffffffffffc 64)) $;
	Move (V_TEMP 0x6a00) (Extract 31 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x6a00))) LittleE 4)
)

(* 0x00123a93: TEST R9B,0x2 *)
(*    1194643: TEST R9B,0x2 *)
| 0x123a93 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x6fb80) (BinOp OP_AND (Extract 7 0 (Var R_R9)) (Word 0x2 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x6fb80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123a97: JZ 0x00123aa8 *)
(*    1194647: JZ 0x00123aa8 *)
| 0x123a97 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123aa8 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123a99: MOVZX EAX,word ptr [RSI] *)
(*    1194649: MOVZX EAX,word ptr [RSI] *)
| 0x123a99 => Some (3,
	Move (V_TEMP 0x11e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 2) $;
	Move R_RAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x11e00)))) (Word 0 64)) (BinOp OP_AND (Var R_RAX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00123a9c: ADD RDI,0x2 *)
(*    1194652: ADD RDI,0x2 *)
| 0x123a9c => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x2 64)) (Var R_RDI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x2 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x2 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123aa0: ADD RSI,0x2 *)
(*    1194656: ADD RSI,0x2 *)
| 0x123aa0 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x2 64)) (Var R_RSI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x2 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x2 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123aa4: MOV word ptr [RDI + -0x2],AX *)
(*    1194660: MOV word ptr [RDI + -0x2],AX *)
| 0x123aa4 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDI) (Word 0xfffffffffffffffe 64)) $;
	Move (V_TEMP 0x6980) (Extract 15 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x6980))) LittleE 2)
)

(* 0x00123aa8: AND R9D,0x1 *)
(*    1194664: AND R9D,0x1 *)
| 0x123aa8 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R9 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0x1 32))) (Word 0 64)) (BinOp OP_AND (Var R_R9) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Extract 31 0 (Var R_R9)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Extract 31 0 (Var R_R9)) (Word 0x0 32))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0xff 32)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123aac: JZ 0x00123ba7 *)
(*    1194668: JZ 0x00123ba7 *)
| 0x123aac => Some (6,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123ba7 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123ab2: MOVZX EAX,byte ptr [RSI] *)
(*    1194674: MOVZX EAX,byte ptr [RSI] *)
| 0x123ab2 => Some (3,
	Move (V_TEMP 0x11d80) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move R_RAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x11d80)))) (Word 0 64)) (BinOp OP_AND (Var R_RAX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00123ab5: MOV byte ptr [RDI],AL *)
(*    1194677: MOV byte ptr [RDI],AL *)
| 0x123ab5 => Some (2,
	Move (V_TEMP 0x6900) (Extract 7 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0x6900))) LittleE 1)
)

(* 0x00123ab7: JMP 0x00123ba7 *)
(*    1194679: JMP 0x00123ba7 *)
| 0x123ab7 => Some (5,
	Jmp (Word 0x123ba7 64)
)

(* 0x00123abc: MOV RDX,RDI *)
(*    1194684: MOV RDX,RDI *)
| 0x123abc => Some (3,
	Move R_RDX (Var R_RDI)
)

(* 0x00123abf: MOV RCX,RDI *)
(*    1194687: MOV RCX,RDI *)
| 0x123abf => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x00123ac2: AND EDX,0x3 *)
(*    1194690: AND EDX,0x3 *)
| 0x123ac2 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0x3 32))) (Word 0 64)) (BinOp OP_AND (Var R_RDX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123ac5: JZ 0x00123b20 *)
(*    1194693: JZ 0x00123b20 *)
| 0x123ac5 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123b20 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123ac7: PUSH R14 *)
(*    1194695: PUSH R14 *)
| 0x123ac7 => Some (2,
	Move (V_TEMP 0x27c80) (Var R_R14) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x27c80))) LittleE 8)
)

(* 0x00123ac9: PUSH RBX *)
(*    1194697: PUSH RBX *)
| 0x123ac9 => Some (1,
	Move (V_TEMP 0x27c80) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x27c80))) LittleE 8)
)

(* 0x00123aca: CMP R9,0x1f *)
(*    1194698: CMP R9,0x1f *)
| 0x123aca => Some (4,
	Move (V_TEMP 0x3ea00) (Var R_R9) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x3ea00)) (Word 0x1f 64))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x3ea00)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3ea00)) (Word 0x1f 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3ea00)) (Word 0x1f 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1f 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x3eb00) (BinOp OP_MINUS (Var (V_TEMP 0x3ea00)) (Word 0x1f 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x3eb00)) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x3eb00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x3eb00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123ace: JBE 0x00123c04 *)
(*    1194702: JBE 0x00123c04 *)
| 0x123ace => Some (6,
	Move (V_TEMP 0x12880) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var R_CF) (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x12880))) (
		Jmp (Word 0x123c04 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123ad4: MOVZX EAX,byte ptr [RSI] *)
(*    1194708: MOVZX EAX,byte ptr [RSI] *)
| 0x123ad4 => Some (3,
	Move (V_TEMP 0x11d80) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move R_RAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x11d80)))) (Word 0 64)) (BinOp OP_AND (Var R_RAX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00123ad7: MOVD XMM1,dword ptr [RSI] *)
(*    1194711: MOVD XMM1,dword ptr [RSI] *)
| 0x123ad7 => Some (4,
	Move (V_TEMP 0x11e80) (Load (Var V_MEM64) (Var R_RSI) LittleE 4) $;
	Move R_YMM1 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0x11e80)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM1) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123adb: CMP RDX,0x2 *)
(*    1194715: CMP RDX,0x2 *)
| 0x123adb => Some (4,
	Move (V_TEMP 0x3ea00) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x3ea00)) (Word 0x2 64))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x3ea00)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3ea00)) (Word 0x2 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3ea00)) (Word 0x2 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x3eb00) (BinOp OP_MINUS (Var (V_TEMP 0x3ea00)) (Word 0x2 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x3eb00)) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x3eb00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x3eb00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123adf: JZ 0x00123c6f *)
(*    1194719: JZ 0x00123c6f *)
| 0x123adf => Some (6,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123c6f 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123ae5: CMP RDX,0x3 *)
(*    1194725: CMP RDX,0x3 *)
| 0x123ae5 => Some (4,
	Move (V_TEMP 0x3ea00) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x3ea00)) (Word 0x3 64))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x3ea00)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3ea00)) (Word 0x3 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3ea00)) (Word 0x3 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x3 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x3eb00) (BinOp OP_MINUS (Var (V_TEMP 0x3ea00)) (Word 0x3 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x3eb00)) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x3eb00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x3eb00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123ae9: JZ 0x00123cfb *)
(*    1194729: JZ 0x00123cfb *)
| 0x123ae9 => Some (6,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123cfb 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123aef: MOVZX EAX,byte ptr [RSI + 0x2] *)
(*    1194735: MOVZX EAX,byte ptr [RSI + 0x2] *)
| 0x123aef => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RSI) (Word 0x2 64)) $;
	Move (V_TEMP 0x11d80) (Load (Var V_MEM64) (Var (V_TEMP 0x4780)) LittleE 1) $;
	Move R_RAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x11d80)))) (Word 0 64)) (BinOp OP_AND (Var R_RAX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00123af3: MOVZX EDX,word ptr [RSI] *)
(*    1194739: MOVZX EDX,word ptr [RSI] *)
| 0x123af3 => Some (3,
	Move (V_TEMP 0x11e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 2) $;
	Move R_RDX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x11e00)))) (Word 0 64)) (BinOp OP_AND (Var R_RDX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x00123af6: LEA R10,[R9 + -0x4] *)
(*    1194742: LEA R10,[R9 + -0x4] *)
| 0x123af6 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_R9) (Word 0xfffffffffffffffc 64)) $;
	Move R_R10 (Var (V_TEMP 0x4780))
)

(* 0x00123afa: LEA RBX,[RSI + 0x3] *)
(*    1194746: LEA RBX,[RSI + 0x3] *)
| 0x123afa => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RSI) (Word 0x3 64)) $;
	Move R_RBX (Var (V_TEMP 0x4780))
)

(* 0x00123afe: LEA R11,[RDI + 0x3] *)
(*    1194750: LEA R11,[RDI + 0x3] *)
| 0x123afe => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDI) (Word 0x3 64)) $;
	Move R_R11 (Var (V_TEMP 0x4780))
)

(* 0x00123b02: AND R10,-0x10 *)
(*    1194754: AND R10,-0x10 *)
| 0x123b02 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R10 (BinOp OP_AND (Var R_R10) (Word 0xfffffffffffffff0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R10) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R10) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b06: LEA R14,[R9 + -0x3] *)
(*    1194758: LEA R14,[R9 + -0x3] *)
| 0x123b06 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_R9) (Word 0xfffffffffffffffd 64)) $;
	Move R_R14 (Var (V_TEMP 0x4780))
)

(* 0x00123b0a: MOV word ptr [RDI],DX *)
(*    1194762: MOV word ptr [RDI],DX *)
| 0x123b0a => Some (3,
	Move (V_TEMP 0x6980) (Extract 15 0 (Var R_RDX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x6980))) LittleE 2)
)

(* 0x00123b0d: LEA RCX,[RSI + R10*0x1 + 0x3] *)
(*    1194765: LEA RCX,[RSI + R10*0x1 + 0x3] *)
| 0x123b0d => Some (5,
	Move (V_TEMP 0x4f00) (BinOp OP_PLUS (Word 0x3 64) (Var R_RSI)) $;
	Move (V_TEMP 0x4f80) (BinOp OP_TIMES (Var R_R10) (Word 0x1 64)) $;
	Move (V_TEMP 0x5080) (BinOp OP_PLUS (Var (V_TEMP 0x4f00)) (Var (V_TEMP 0x4f80))) $;
	Move R_RCX (Var (V_TEMP 0x5080))
)

(* 0x00123b12: MOV RDX,R11 *)
(*    1194770: MOV RDX,R11 *)
| 0x123b12 => Some (3,
	Move R_RDX (Var R_R11)
)

(* 0x00123b15: MOV byte ptr [RDI + 0x2],AL *)
(*    1194773: MOV byte ptr [RDI + 0x2],AL *)
| 0x123b15 => Some (3,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDI) (Word 0x2 64)) $;
	Move (V_TEMP 0x6900) (Extract 7 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0x6900))) LittleE 1)
)

(* 0x00123b18: MOV RAX,RBX *)
(*    1194776: MOV RAX,RBX *)
| 0x123b18 => Some (3,
	Move R_RAX (Var R_RBX)
)

(* 0x00123b1b: JMP 0x00123bf1 *)
(*    1194779: JMP 0x00123bf1 *)
| 0x123b1b => Some (5,
	Jmp (Word 0x123bf1 64)
)

(* 0x00123b20: MOV R10,R9 *)
(*    1194784: MOV R10,R9 *)
| 0x123b20 => Some (3,
	Move R_R10 (Var R_R9)
)

(* 0x00123b23: AND R10,-0x10 *)
(*    1194787: AND R10,-0x10 *)
| 0x123b23 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R10 (BinOp OP_AND (Var R_R10) (Word 0xfffffffffffffff0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R10) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R10) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b27: LEA RDX,[RSI + R10*0x1] *)
(*    1194791: LEA RDX,[RSI + R10*0x1] *)
| 0x123b27 => Some (4,
	Move (V_TEMP 0x4980) (BinOp OP_TIMES (Var R_R10) (Word 0x1 64)) $;
	Move (V_TEMP 0x4a80) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x4980))) $;
	Move R_RDX (Var (V_TEMP 0x4a80))
)

(* 0x00123b2b: JMP 0x00123b50 *)
(*    1194795: JMP 0x00123b50 *)
| 0x123b2b => Some (2,
	Jmp (Word 0x123b50 64)
)

(* 0x00123b40: MOVDQU XMM0,xmmword ptr [RSI] *)
(*    1194816: MOVDQU XMM0,xmmword ptr [RSI] *)
| 0x123b40 => Some (4,
	Move (V_TEMP 0x6b80) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Var (V_TEMP 0x6b80))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123b44: ADD RDI,0x10 *)
(*    1194820: ADD RDI,0x10 *)
| 0x123b44 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) (Var R_RDI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b48: ADD RSI,0x10 *)
(*    1194824: ADD RSI,0x10 *)
| 0x123b48 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) (Var R_RSI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b4c: MOVUPS xmmword ptr [RDI + -0x10],XMM0 *)
(*    1194828: MOVUPS xmmword ptr [RDI + -0x10],XMM0 *)
| 0x123b4c => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDI) (Word 0xfffffffffffffff0 64)) $;
	Move (V_TEMP 0x6b80) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0x6b80))) LittleE 16)
)

(* 0x00123b50: CMP RSI,RDX *)
(*    1194832: CMP RSI,RDX *)
| 0x123b50 => Some (3,
	Move (V_TEMP 0x3f000) (Var R_RSI) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x3f000)) (Var R_RDX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x3f000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RDX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x3f100) (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x3f100)) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x3f100)) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x3f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b53: JNZ 0x00123b40 *)
(*    1194835: JNZ 0x00123b40 *)
| 0x123b53 => Some (2,
	Move (V_TEMP 0x12780) (UnOp OP_NOT (Var R_ZF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x12780))) (
		Jmp (Word 0x123b40 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123b55: LEA RDX,[R10 + RCX*0x1] *)
(*    1194837: LEA RDX,[R10 + RCX*0x1] *)
| 0x123b55 => Some (4,
	Move (V_TEMP 0x4980) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0x4a80) (BinOp OP_PLUS (Var R_R10) (Var (V_TEMP 0x4980))) $;
	Move R_RDX (Var (V_TEMP 0x4a80))
)

(* 0x00123b59: MOV RCX,R9 *)
(*    1194841: MOV RCX,R9 *)
| 0x123b59 => Some (3,
	Move R_RCX (Var R_R9)
)

(* 0x00123b5c: ADD RAX,R10 *)
(*    1194844: ADD RAX,R10 *)
| 0x123b5c => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Var R_R10)) (Var R_RAX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Var R_R10)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Var R_R10)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b5f: SUB RCX,R10 *)
(*    1194847: SUB RCX,R10 *)
| 0x123b5f => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_RCX) (Var R_R10))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RCX) (Var R_R10)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RCX) (Var R_R10)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (BinOp OP_MINUS (Var R_RCX) (Var R_R10)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b62: AND R9D,0x8 *)
(*    1194850: AND R9D,0x8 *)
| 0x123b62 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R9 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0x8 32))) (Word 0 64)) (BinOp OP_AND (Var R_R9) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Extract 31 0 (Var R_R9)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Extract 31 0 (Var R_R9)) (Word 0x0 32))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0xff 32)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b66: JZ 0x00123b77 *)
(*    1194854: JZ 0x00123b77 *)
| 0x123b66 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123b77 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123b68: MOV RSI,qword ptr [RAX] *)
(*    1194856: MOV RSI,qword ptr [RAX] *)
| 0x123b68 => Some (3,
	Move (V_TEMP 0x11f00) (Load (Var V_MEM64) (Var R_RAX) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x11f00))
)

(* 0x00123b6b: ADD RDX,0x8 *)
(*    1194859: ADD RDX,0x8 *)
| 0x123b6b => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) (Var R_RDX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b6f: ADD RAX,0x8 *)
(*    1194863: ADD RAX,0x8 *)
| 0x123b6f => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) (Var R_RAX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b73: MOV qword ptr [RDX + -0x8],RSI *)
(*    1194867: MOV qword ptr [RDX + -0x8],RSI *)
| 0x123b73 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff8 64)) $;
	Move (V_TEMP 0x6a80) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x6a80))) LittleE 8)
)

(* 0x00123b77: TEST CL,0x4 *)
(*    1194871: TEST CL,0x4 *)
| 0x123b77 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x6fb80) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x4 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x6fb80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b7a: JZ 0x00123b89 *)
(*    1194874: JZ 0x00123b89 *)
| 0x123b7a => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123b89 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123b7c: MOV ESI,dword ptr [RAX] *)
(*    1194876: MOV ESI,dword ptr [RAX] *)
| 0x123b7c => Some (2,
	Move (V_TEMP 0x11e80) (Load (Var V_MEM64) (Var R_RAX) LittleE 4) $;
	Move R_RSI (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x11e80))) (Word 0 64)) (BinOp OP_AND (Var R_RSI) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x00123b7e: ADD RDX,0x4 *)
(*    1194878: ADD RDX,0x4 *)
| 0x123b7e => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Word 0x4 64)) (Var R_RDX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Word 0x4 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Word 0x4 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b82: ADD RAX,0x4 *)
(*    1194882: ADD RAX,0x4 *)
| 0x123b82 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x4 64)) (Var R_RAX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x4 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x4 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b86: MOV dword ptr [RDX + -0x4],ESI *)
(*    1194886: MOV dword ptr [RDX + -0x4],ESI *)
| 0x123b86 => Some (3,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffffc 64)) $;
	Move (V_TEMP 0x6a00) (Extract 31 0 (Var R_RSI)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x6a00))) LittleE 4)
)

(* 0x00123b89: TEST CL,0x2 *)
(*    1194889: TEST CL,0x2 *)
| 0x123b89 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x6fb80) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x2 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x6fb80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b8c: JZ 0x00123b9d *)
(*    1194892: JZ 0x00123b9d *)
| 0x123b8c => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123b9d 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123b8e: MOVZX ESI,word ptr [RAX] *)
(*    1194894: MOVZX ESI,word ptr [RAX] *)
| 0x123b8e => Some (3,
	Move (V_TEMP 0x11e00) (Load (Var V_MEM64) (Var R_RAX) LittleE 2) $;
	Move R_RSI (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x11e00)))) (Word 0 64)) (BinOp OP_AND (Var R_RSI) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x00123b91: ADD RDX,0x2 *)
(*    1194897: ADD RDX,0x2 *)
| 0x123b91 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Word 0x2 64)) (Var R_RDX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Word 0x2 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Word 0x2 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b95: ADD RAX,0x2 *)
(*    1194901: ADD RAX,0x2 *)
| 0x123b95 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x2 64)) (Var R_RAX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x2 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x2 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123b99: MOV word ptr [RDX + -0x2],SI *)
(*    1194905: MOV word ptr [RDX + -0x2],SI *)
| 0x123b99 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffffe 64)) $;
	Move (V_TEMP 0x6980) (Extract 15 0 (Var R_RSI)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x6980))) LittleE 2)
)

(* 0x00123b9d: AND ECX,0x1 *)
(*    1194909: AND ECX,0x1 *)
| 0x123b9d => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0x1 32))) (Word 0 64)) (BinOp OP_AND (Var R_RCX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123ba0: JZ 0x00123ba7 *)
(*    1194912: JZ 0x00123ba7 *)
| 0x123ba0 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123ba7 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123ba2: MOVZX EAX,byte ptr [RAX] *)
(*    1194914: MOVZX EAX,byte ptr [RAX] *)
| 0x123ba2 => Some (3,
	Move (V_TEMP 0x11d80) (Load (Var V_MEM64) (Var R_RAX) LittleE 1) $;
	Move R_RAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x11d80)))) (Word 0 64)) (BinOp OP_AND (Var R_RAX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00123ba5: MOV byte ptr [RDX],AL *)
(*    1194917: MOV byte ptr [RDX],AL *)
| 0x123ba5 => Some (2,
	Move (V_TEMP 0x6900) (Extract 7 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0x6900))) LittleE 1)
)

(* 0x00123ba7: MOV RAX,R8 *)
(*    1194919: MOV RAX,R8 *)
| 0x123ba7 => Some (3,
	Move R_RAX (Var R_R8)
)

(* 0x00123baa: RET *)
(*    1194922: RET *)
| 0x123baa => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x00123bc0: MOVDQU XMM2,xmmword ptr [RAX + 0x1] *)
(*    1194944: MOVDQU XMM2,xmmword ptr [RAX + 0x1] *)
| 0x123bc0 => Some (5,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x6b80) (Load (Var V_MEM64) (Var (V_TEMP 0x4780)) LittleE 16) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Var (V_TEMP 0x6b80))) (Word 0 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123bc5: PSHUFD XMM0,XMM1,0x0 *)
(*    1194949: PSHUFD XMM0,XMM1,0x0 *)
| 0x123bc5 => Some (5,
	Move (V_TEMP 0xb1b00) (Extract 31 0 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1b80) (Extract 63 32 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1c00) (Extract 95 64 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1c80) (Extract 127 96 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123bca: ADD RAX,0x10 *)
(*    1194954: ADD RAX,0x10 *)
| 0x123bca => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) (Var R_RAX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123bce: MOVD XMM1,dword ptr [RAX + -0x3] *)
(*    1194958: MOVD XMM1,dword ptr [RAX + -0x3] *)
| 0x123bce => Some (5,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RAX) (Word 0xfffffffffffffffd 64)) $;
	Move (V_TEMP 0x11e80) (Load (Var V_MEM64) (Var (V_TEMP 0x4780)) LittleE 4) $;
	Move R_YMM1 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0x11e80)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM1) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123bd3: ADD RDX,0x10 *)
(*    1194963: ADD RDX,0x10 *)
| 0x123bd3 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) (Var R_RDX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123bd7: SHUFPS XMM0,XMM2,0x0 *)
(*    1194967: SHUFPS XMM0,XMM2,0x0 *)
| 0x123bd7 => Some (4,
	Move (V_TEMP 0xbaf00) (Extract 31 0 (Var R_YMM2)) $;
	Move (V_TEMP 0xbaf80) (Extract 63 32 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb000) (Extract 95 64 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb080) (Extract 127 96 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb100) (Extract 31 0 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb180) (Extract 63 32 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb200) (Extract 95 64 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb280) (Extract 127 96 (Var R_YMM0)) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123bdb: SHUFPS XMM0,XMM2,0x98 *)
(*    1194971: SHUFPS XMM0,XMM2,0x98 *)
| 0x123bdb => Some (4,
	Move (V_TEMP 0xbaf00) (Extract 31 0 (Var R_YMM2)) $;
	Move (V_TEMP 0xbaf80) (Extract 63 32 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb000) (Extract 95 64 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb080) (Extract 127 96 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb100) (Extract 31 0 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb180) (Extract 63 32 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb200) (Extract 95 64 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb280) (Extract 127 96 (Var R_YMM0)) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x2 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x2 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x2 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x2 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x1 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x1 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x1 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x1 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x2 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x2 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x2 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x2 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123bdf: PSLLD XMM2,0x8 *)
(*    1194975: PSLLD XMM2,0x8 *)
| 0x123bdf => Some (5,
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 31 0 (Var R_YMM2)) (Word 0x8 32))) (Word 0 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 63 32 (Var R_YMM2)) (Word 0x8 32))) (Word 32 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 95 64 (Var R_YMM2)) (Word 0x8 32))) (Word 64 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 127 96 (Var R_YMM2)) (Word 0x8 32))) (Word 96 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123be4: PSRLD XMM0,0x18 *)
(*    1194980: PSRLD XMM0,0x18 *)
| 0x123be4 => Some (5,
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 31 0 (Var R_YMM0)) (Word 0x18 32))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 63 32 (Var R_YMM0)) (Word 0x18 32))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 95 64 (Var R_YMM0)) (Word 0x18 32))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 127 96 (Var R_YMM0)) (Word 0x18 32))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123be9: POR XMM0,XMM2 *)
(*    1194985: POR XMM0,XMM2 *)
| 0x123be9 => Some (4,
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_OR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM2)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123bed: MOVUPS xmmword ptr [RDX + -0x10],XMM0 *)
(*    1194989: MOVUPS xmmword ptr [RDX + -0x10],XMM0 *)
| 0x123bed => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff0 64)) $;
	Move (V_TEMP 0x6b80) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0x6b80))) LittleE 16)
)

(* 0x00123bf1: CMP RAX,RCX *)
(*    1194993: CMP RAX,RCX *)
| 0x123bf1 => Some (3,
	Move (V_TEMP 0x3f000) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x3f000)) (Var R_RCX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x3f000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x3f100) (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x3f100)) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x3f100)) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x3f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123bf4: JNZ 0x00123bc0 *)
(*    1194996: JNZ 0x00123bc0 *)
| 0x123bf4 => Some (2,
	Move (V_TEMP 0x12780) (UnOp OP_NOT (Var R_ZF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x12780))) (
		Jmp (Word 0x123bc0 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123bf6: MOV R9,R14 *)
(*    1194998: MOV R9,R14 *)
| 0x123bf6 => Some (3,
	Move R_R9 (Var R_R14)
)

(* 0x00123bf9: LEA RSI,[RBX + R10*0x1] *)
(*    1195001: LEA RSI,[RBX + R10*0x1] *)
| 0x123bf9 => Some (4,
	Move (V_TEMP 0x4980) (BinOp OP_TIMES (Var R_R10) (Word 0x1 64)) $;
	Move (V_TEMP 0x4a80) (BinOp OP_PLUS (Var R_RBX) (Var (V_TEMP 0x4980))) $;
	Move R_RSI (Var (V_TEMP 0x4a80))
)

(* 0x00123bfd: LEA RDI,[R11 + R10*0x1] *)
(*    1195005: LEA RDI,[R11 + R10*0x1] *)
| 0x123bfd => Some (4,
	Move (V_TEMP 0x4980) (BinOp OP_TIMES (Var R_R10) (Word 0x1 64)) $;
	Move (V_TEMP 0x4a80) (BinOp OP_PLUS (Var R_R11) (Var (V_TEMP 0x4980))) $;
	Move R_RDI (Var (V_TEMP 0x4a80))
)

(* 0x00123c01: SUB R9,R10 *)
(*    1195009: SUB R9,R10 *)
| 0x123c01 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_R9) (Var R_R10))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R9) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R9) (Var R_R10)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R9) (Var R_R10)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R9 (BinOp OP_MINUS (Var R_R9) (Var R_R10)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R9) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R9) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_R9) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c04: TEST R9B,0x10 *)
(*    1195012: TEST R9B,0x10 *)
| 0x123c04 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x6fb80) (BinOp OP_AND (Extract 7 0 (Var R_R9)) (Word 0x10 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x6fb80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c08: JZ 0x00123d7b *)
(*    1195016: JZ 0x00123d7b *)
| 0x123c08 => Some (6,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123d7b 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123c0e: MOVDQU XMM0,xmmword ptr [RSI] *)
(*    1195022: MOVDQU XMM0,xmmword ptr [RSI] *)
| 0x123c0e => Some (4,
	Move (V_TEMP 0x6b80) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Var (V_TEMP 0x6b80))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123c12: LEA RAX,[RDI + 0x10] *)
(*    1195026: LEA RAX,[RDI + 0x10] *)
| 0x123c12 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move R_RAX (Var (V_TEMP 0x4780))
)

(* 0x00123c16: ADD RSI,0x10 *)
(*    1195030: ADD RSI,0x10 *)
| 0x123c16 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) (Var R_RSI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c1a: MOVUPS xmmword ptr [RDI],XMM0 *)
(*    1195034: MOVUPS xmmword ptr [RDI],XMM0 *)
| 0x123c1a => Some (3,
	Move (V_TEMP 0x6b80) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0x6b80))) LittleE 16)
)

(* 0x00123c1d: TEST R9B,0x8 *)
(*    1195037: TEST R9B,0x8 *)
| 0x123c1d => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x6fb80) (BinOp OP_AND (Extract 7 0 (Var R_R9)) (Word 0x8 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x6fb80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c21: JZ 0x00123d83 *)
(*    1195041: JZ 0x00123d83 *)
| 0x123c21 => Some (6,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123d83 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123c27: MOV RDX,qword ptr [RSI] *)
(*    1195047: MOV RDX,qword ptr [RSI] *)
| 0x123c27 => Some (3,
	Move (V_TEMP 0x11f00) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x11f00))
)

(* 0x00123c2a: LEA RDI,[RAX + 0x8] *)
(*    1195050: LEA RDI,[RAX + 0x8] *)
| 0x123c2a => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move R_RDI (Var (V_TEMP 0x4780))
)

(* 0x00123c2e: ADD RSI,0x8 *)
(*    1195054: ADD RSI,0x8 *)
| 0x123c2e => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) (Var R_RSI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c32: MOV qword ptr [RAX],RDX *)
(*    1195058: MOV qword ptr [RAX],RDX *)
| 0x123c32 => Some (3,
	Move (V_TEMP 0x6a80) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x6a80))) LittleE 8)
)

(* 0x00123c35: TEST R9B,0x4 *)
(*    1195061: TEST R9B,0x4 *)
| 0x123c35 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x6fb80) (BinOp OP_AND (Extract 7 0 (Var R_R9)) (Word 0x4 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x6fb80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c39: JZ 0x00123c48 *)
(*    1195065: JZ 0x00123c48 *)
| 0x123c39 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123c48 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123c3b: MOV EAX,dword ptr [RSI] *)
(*    1195067: MOV EAX,dword ptr [RSI] *)
| 0x123c3b => Some (2,
	Move (V_TEMP 0x11e80) (Load (Var V_MEM64) (Var R_RSI) LittleE 4) $;
	Move R_RAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x11e80))) (Word 0 64)) (BinOp OP_AND (Var R_RAX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00123c3d: ADD RDI,0x4 *)
(*    1195069: ADD RDI,0x4 *)
| 0x123c3d => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x4 64)) (Var R_RDI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x4 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x4 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c41: ADD RSI,0x4 *)
(*    1195073: ADD RSI,0x4 *)
| 0x123c41 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x4 64)) (Var R_RSI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x4 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x4 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c45: MOV dword ptr [RDI + -0x4],EAX *)
(*    1195077: MOV dword ptr [RDI + -0x4],EAX *)
| 0x123c45 => Some (3,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDI) (Word 0xfffffffffffffffc 64)) $;
	Move (V_TEMP 0x6a00) (Extract 31 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x6a00))) LittleE 4)
)

(* 0x00123c48: TEST R9B,0x2 *)
(*    1195080: TEST R9B,0x2 *)
| 0x123c48 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x6fb80) (BinOp OP_AND (Extract 7 0 (Var R_R9)) (Word 0x2 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x6fb80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x6fb80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c4c: JZ 0x00123c5d *)
(*    1195084: JZ 0x00123c5d *)
| 0x123c4c => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123c5d 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123c4e: MOVZX EAX,word ptr [RSI] *)
(*    1195086: MOVZX EAX,word ptr [RSI] *)
| 0x123c4e => Some (3,
	Move (V_TEMP 0x11e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 2) $;
	Move R_RAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x11e00)))) (Word 0 64)) (BinOp OP_AND (Var R_RAX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00123c51: ADD RDI,0x2 *)
(*    1195089: ADD RDI,0x2 *)
| 0x123c51 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x2 64)) (Var R_RDI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x2 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x2 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c55: ADD RSI,0x2 *)
(*    1195093: ADD RSI,0x2 *)
| 0x123c55 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x2 64)) (Var R_RSI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x2 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x2 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c59: MOV word ptr [RDI + -0x2],AX *)
(*    1195097: MOV word ptr [RDI + -0x2],AX *)
| 0x123c59 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDI) (Word 0xfffffffffffffffe 64)) $;
	Move (V_TEMP 0x6980) (Extract 15 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x6980))) LittleE 2)
)

(* 0x00123c5d: AND R9D,0x1 *)
(*    1195101: AND R9D,0x1 *)
| 0x123c5d => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R9 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0x1 32))) (Word 0 64)) (BinOp OP_AND (Var R_R9) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Extract 31 0 (Var R_R9)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Extract 31 0 (Var R_R9)) (Word 0x0 32))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0xff 32)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c61: JZ 0x00123c68 *)
(*    1195105: JZ 0x00123c68 *)
| 0x123c61 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x123c68 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123c63: MOVZX EAX,byte ptr [RSI] *)
(*    1195107: MOVZX EAX,byte ptr [RSI] *)
| 0x123c63 => Some (3,
	Move (V_TEMP 0x11d80) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move R_RAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x11d80)))) (Word 0 64)) (BinOp OP_AND (Var R_RAX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00123c66: MOV byte ptr [RDI],AL *)
(*    1195110: MOV byte ptr [RDI],AL *)
| 0x123c66 => Some (2,
	Move (V_TEMP 0x6900) (Extract 7 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0x6900))) LittleE 1)
)

(* 0x00123c68: MOV RAX,R8 *)
(*    1195112: MOV RAX,R8 *)
| 0x123c68 => Some (3,
	Move R_RAX (Var R_R8)
)

(* 0x00123c6b: POP RBX *)
(*    1195115: POP RBX *)
| 0x123c6b => Some (1,
	Move (V_TEMP 0x55200) (Word 0x0 64) $;
	Move (V_TEMP 0x55200) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0x55200))
)

(* 0x00123c6c: POP R14 *)
(*    1195116: POP R14 *)
| 0x123c6c => Some (2,
	Move (V_TEMP 0x55200) (Word 0x0 64) $;
	Move (V_TEMP 0x55200) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R14 (Var (V_TEMP 0x55200))
)

(* 0x00123c6e: RET *)
(*    1195118: RET *)
| 0x123c6e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x00123c6f: MOVZX EAX,word ptr [RSI] *)
(*    1195119: MOVZX EAX,word ptr [RSI] *)
| 0x123c6f => Some (3,
	Move (V_TEMP 0x11e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 2) $;
	Move R_RAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x11e00)))) (Word 0 64)) (BinOp OP_AND (Var R_RAX) (Word 0xFFFFFFFF00000000 64))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00123c72: LEA R10,[R9 + -0x4] *)
(*    1195122: LEA R10,[R9 + -0x4] *)
| 0x123c72 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_R9) (Word 0xfffffffffffffffc 64)) $;
	Move R_R10 (Var (V_TEMP 0x4780))
)

(* 0x00123c76: LEA RBX,[RSI + 0x2] *)
(*    1195126: LEA RBX,[RSI + 0x2] *)
| 0x123c76 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RSI) (Word 0x2 64)) $;
	Move R_RBX (Var (V_TEMP 0x4780))
)

(* 0x00123c7a: LEA R11,[RDI + 0x2] *)
(*    1195130: LEA R11,[RDI + 0x2] *)
| 0x123c7a => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDI) (Word 0x2 64)) $;
	Move R_R11 (Var (V_TEMP 0x4780))
)

(* 0x00123c7e: AND R10,-0x10 *)
(*    1195134: AND R10,-0x10 *)
| 0x123c7e => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R10 (BinOp OP_AND (Var R_R10) (Word 0xfffffffffffffff0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R10) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R10) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123c82: LEA R14,[R9 + -0x2] *)
(*    1195138: LEA R14,[R9 + -0x2] *)
| 0x123c82 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_R9) (Word 0xfffffffffffffffe 64)) $;
	Move R_R14 (Var (V_TEMP 0x4780))
)

(* 0x00123c86: MOV word ptr [RDI],AX *)
(*    1195142: MOV word ptr [RDI],AX *)
| 0x123c86 => Some (3,
	Move (V_TEMP 0x6980) (Extract 15 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x6980))) LittleE 2)
)

(* 0x00123c89: LEA RCX,[RSI + R10*0x1 + 0x2] *)
(*    1195145: LEA RCX,[RSI + R10*0x1 + 0x2] *)
| 0x123c89 => Some (5,
	Move (V_TEMP 0x4f00) (BinOp OP_PLUS (Word 0x2 64) (Var R_RSI)) $;
	Move (V_TEMP 0x4f80) (BinOp OP_TIMES (Var R_R10) (Word 0x1 64)) $;
	Move (V_TEMP 0x5080) (BinOp OP_PLUS (Var (V_TEMP 0x4f00)) (Var (V_TEMP 0x4f80))) $;
	Move R_RCX (Var (V_TEMP 0x5080))
)

(* 0x00123c8e: MOV RAX,RBX *)
(*    1195150: MOV RAX,RBX *)
| 0x123c8e => Some (3,
	Move R_RAX (Var R_RBX)
)

(* 0x00123c91: MOV RDX,R11 *)
(*    1195153: MOV RDX,R11 *)
| 0x123c91 => Some (3,
	Move R_RDX (Var R_R11)
)

(* 0x00123c94: JMP 0x00123cf1 *)
(*    1195156: JMP 0x00123cf1 *)
| 0x123c94 => Some (2,
	Jmp (Word 0x123cf1 64)
)

(* 0x00123cc0: MOVDQU XMM2,xmmword ptr [RAX + 0x2] *)
(*    1195200: MOVDQU XMM2,xmmword ptr [RAX + 0x2] *)
| 0x123cc0 => Some (5,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RAX) (Word 0x2 64)) $;
	Move (V_TEMP 0x6b80) (Load (Var V_MEM64) (Var (V_TEMP 0x4780)) LittleE 16) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Var (V_TEMP 0x6b80))) (Word 0 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123cc5: PSHUFD XMM0,XMM1,0x0 *)
(*    1195205: PSHUFD XMM0,XMM1,0x0 *)
| 0x123cc5 => Some (5,
	Move (V_TEMP 0xb1b00) (Extract 31 0 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1b80) (Extract 63 32 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1c00) (Extract 95 64 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1c80) (Extract 127 96 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123cca: ADD RAX,0x10 *)
(*    1195210: ADD RAX,0x10 *)
| 0x123cca => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) (Var R_RAX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123cce: MOVD XMM1,dword ptr [RAX + -0x2] *)
(*    1195214: MOVD XMM1,dword ptr [RAX + -0x2] *)
| 0x123cce => Some (5,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RAX) (Word 0xfffffffffffffffe 64)) $;
	Move (V_TEMP 0x11e80) (Load (Var V_MEM64) (Var (V_TEMP 0x4780)) LittleE 4) $;
	Move R_YMM1 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0x11e80)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM1) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123cd3: ADD RDX,0x10 *)
(*    1195219: ADD RDX,0x10 *)
| 0x123cd3 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) (Var R_RDX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123cd7: SHUFPS XMM0,XMM2,0x0 *)
(*    1195223: SHUFPS XMM0,XMM2,0x0 *)
| 0x123cd7 => Some (4,
	Move (V_TEMP 0xbaf00) (Extract 31 0 (Var R_YMM2)) $;
	Move (V_TEMP 0xbaf80) (Extract 63 32 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb000) (Extract 95 64 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb080) (Extract 127 96 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb100) (Extract 31 0 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb180) (Extract 63 32 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb200) (Extract 95 64 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb280) (Extract 127 96 (Var R_YMM0)) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123cdb: SHUFPS XMM0,XMM2,0x98 *)
(*    1195227: SHUFPS XMM0,XMM2,0x98 *)
| 0x123cdb => Some (4,
	Move (V_TEMP 0xbaf00) (Extract 31 0 (Var R_YMM2)) $;
	Move (V_TEMP 0xbaf80) (Extract 63 32 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb000) (Extract 95 64 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb080) (Extract 127 96 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb100) (Extract 31 0 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb180) (Extract 63 32 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb200) (Extract 95 64 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb280) (Extract 127 96 (Var R_YMM0)) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x2 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x2 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x2 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x2 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x1 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x1 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x1 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x1 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x2 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x2 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x2 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x2 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123cdf: PSLLD XMM2,0x10 *)
(*    1195231: PSLLD XMM2,0x10 *)
| 0x123cdf => Some (5,
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 31 0 (Var R_YMM2)) (Word 0x10 32))) (Word 0 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 63 32 (Var R_YMM2)) (Word 0x10 32))) (Word 32 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 95 64 (Var R_YMM2)) (Word 0x10 32))) (Word 64 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 127 96 (Var R_YMM2)) (Word 0x10 32))) (Word 96 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123ce4: PSRLD XMM0,0x10 *)
(*    1195236: PSRLD XMM0,0x10 *)
| 0x123ce4 => Some (5,
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 31 0 (Var R_YMM0)) (Word 0x10 32))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 63 32 (Var R_YMM0)) (Word 0x10 32))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 95 64 (Var R_YMM0)) (Word 0x10 32))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 127 96 (Var R_YMM0)) (Word 0x10 32))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123ce9: POR XMM0,XMM2 *)
(*    1195241: POR XMM0,XMM2 *)
| 0x123ce9 => Some (4,
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_OR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM2)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123ced: MOVUPS xmmword ptr [RDX + -0x10],XMM0 *)
(*    1195245: MOVUPS xmmword ptr [RDX + -0x10],XMM0 *)
| 0x123ced => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff0 64)) $;
	Move (V_TEMP 0x6b80) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0x6b80))) LittleE 16)
)

(* 0x00123cf1: CMP RAX,RCX *)
(*    1195249: CMP RAX,RCX *)
| 0x123cf1 => Some (3,
	Move (V_TEMP 0x3f000) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x3f000)) (Var R_RCX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x3f000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x3f100) (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x3f100)) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x3f100)) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x3f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123cf4: JNZ 0x00123cc0 *)
(*    1195252: JNZ 0x00123cc0 *)
| 0x123cf4 => Some (2,
	Move (V_TEMP 0x12780) (UnOp OP_NOT (Var R_ZF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x12780))) (
		Jmp (Word 0x123cc0 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123cf6: JMP 0x00123bf6 *)
(*    1195254: JMP 0x00123bf6 *)
| 0x123cf6 => Some (5,
	Jmp (Word 0x123bf6 64)
)

(* 0x00123cfb: LEA R10,[R9 + -0x4] *)
(*    1195259: LEA R10,[R9 + -0x4] *)
| 0x123cfb => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_R9) (Word 0xfffffffffffffffc 64)) $;
	Move R_R10 (Var (V_TEMP 0x4780))
)

(* 0x00123cff: LEA RBX,[RSI + 0x1] *)
(*    1195263: LEA RBX,[RSI + 0x1] *)
| 0x123cff => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RSI) (Word 0x1 64)) $;
	Move R_RBX (Var (V_TEMP 0x4780))
)

(* 0x00123d03: MOV byte ptr [RDI],AL *)
(*    1195267: MOV byte ptr [RDI],AL *)
| 0x123d03 => Some (2,
	Move (V_TEMP 0x6900) (Extract 7 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0x6900))) LittleE 1)
)

(* 0x00123d05: LEA R11,[RDI + 0x1] *)
(*    1195269: LEA R11,[RDI + 0x1] *)
| 0x123d05 => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move R_R11 (Var (V_TEMP 0x4780))
)

(* 0x00123d09: AND R10,-0x10 *)
(*    1195273: AND R10,-0x10 *)
| 0x123d09 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R10 (BinOp OP_AND (Var R_R10) (Word 0xfffffffffffffff0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R10) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R10) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123d0d: LEA R14,[R9 + -0x1] *)
(*    1195277: LEA R14,[R9 + -0x1] *)
| 0x123d0d => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_R9) (Word 0xffffffffffffffff 64)) $;
	Move R_R14 (Var (V_TEMP 0x4780))
)

(* 0x00123d11: MOV RAX,RBX *)
(*    1195281: MOV RAX,RBX *)
| 0x123d11 => Some (3,
	Move R_RAX (Var R_RBX)
)

(* 0x00123d14: LEA RCX,[RSI + R10*0x1 + 0x1] *)
(*    1195284: LEA RCX,[RSI + R10*0x1 + 0x1] *)
| 0x123d14 => Some (5,
	Move (V_TEMP 0x4f00) (BinOp OP_PLUS (Word 0x1 64) (Var R_RSI)) $;
	Move (V_TEMP 0x4f80) (BinOp OP_TIMES (Var R_R10) (Word 0x1 64)) $;
	Move (V_TEMP 0x5080) (BinOp OP_PLUS (Var (V_TEMP 0x4f00)) (Var (V_TEMP 0x4f80))) $;
	Move R_RCX (Var (V_TEMP 0x5080))
)

(* 0x00123d19: MOV RDX,R11 *)
(*    1195289: MOV RDX,R11 *)
| 0x123d19 => Some (3,
	Move R_RDX (Var R_R11)
)

(* 0x00123d1c: JMP 0x00123d71 *)
(*    1195292: JMP 0x00123d71 *)
| 0x123d1c => Some (2,
	Jmp (Word 0x123d71 64)
)

(* 0x00123d40: MOVDQU XMM2,xmmword ptr [RAX + 0x3] *)
(*    1195328: MOVDQU XMM2,xmmword ptr [RAX + 0x3] *)
| 0x123d40 => Some (5,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RAX) (Word 0x3 64)) $;
	Move (V_TEMP 0x6b80) (Load (Var V_MEM64) (Var (V_TEMP 0x4780)) LittleE 16) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Var (V_TEMP 0x6b80))) (Word 0 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123d45: PSHUFD XMM0,XMM1,0x0 *)
(*    1195333: PSHUFD XMM0,XMM1,0x0 *)
| 0x123d45 => Some (5,
	Move (V_TEMP 0xb1b00) (Extract 31 0 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1b80) (Extract 63 32 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1c00) (Extract 95 64 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1c80) (Extract 127 96 (Var R_YMM1)) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xb1b00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xb1b80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xb1c00))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xb1c80))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123d4a: ADD RAX,0x10 *)
(*    1195338: ADD RAX,0x10 *)
| 0x123d4a => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) (Var R_RAX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123d4e: MOVD XMM1,dword ptr [RAX + -0x1] *)
(*    1195342: MOVD XMM1,dword ptr [RAX + -0x1] *)
| 0x123d4e => Some (5,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RAX) (Word 0xffffffffffffffff 64)) $;
	Move (V_TEMP 0x11e80) (Load (Var V_MEM64) (Var (V_TEMP 0x4780)) LittleE 4) $;
	Move R_YMM1 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0x11e80)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM1) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123d53: ADD RDX,0x10 *)
(*    1195347: ADD RDX,0x10 *)
| 0x123d53 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) (Var R_RDX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123d57: SHUFPS XMM0,XMM2,0x0 *)
(*    1195351: SHUFPS XMM0,XMM2,0x0 *)
| 0x123d57 => Some (4,
	Move (V_TEMP 0xbaf00) (Extract 31 0 (Var R_YMM2)) $;
	Move (V_TEMP 0xbaf80) (Extract 63 32 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb000) (Extract 95 64 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb080) (Extract 127 96 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb100) (Extract 31 0 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb180) (Extract 63 32 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb200) (Extract 95 64 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb280) (Extract 127 96 (Var R_YMM0)) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123d5b: SHUFPS XMM0,XMM2,0x98 *)
(*    1195355: SHUFPS XMM0,XMM2,0x98 *)
| 0x123d5b => Some (4,
	Move (V_TEMP 0xbaf00) (Extract 31 0 (Var R_YMM2)) $;
	Move (V_TEMP 0xbaf80) (Extract 63 32 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb000) (Extract 95 64 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb080) (Extract 127 96 (Var R_YMM2)) $;
	Move (V_TEMP 0xbb100) (Extract 31 0 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb180) (Extract 63 32 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb200) (Extract 95 64 (Var R_YMM0)) $;
	Move (V_TEMP 0xbb280) (Extract 127 96 (Var R_YMM0)) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x2 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbb100))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x2 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbb180))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x2 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb200))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x2 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb280))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x1 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x1 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x1 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x1 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xb1380) (BinOp OP_EQ (Word 0x2 8) (Word 0x0 8)) $;
	Move (V_TEMP 0xb1400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1380))) $;
	Move (V_TEMP 0xb1480) (BinOp OP_TIMES (Var (V_TEMP 0xb1400)) (Var (V_TEMP 0xbaf00))) $;
	Move (V_TEMP 0xb1500) (BinOp OP_EQ (Word 0x2 8) (Word 0x1 8)) $;
	Move (V_TEMP 0xb1580) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1500))) $;
	Move (V_TEMP 0xb1600) (BinOp OP_TIMES (Var (V_TEMP 0xb1580)) (Var (V_TEMP 0xbaf80))) $;
	Move (V_TEMP 0xb1680) (BinOp OP_PLUS (Var (V_TEMP 0xb1480)) (Var (V_TEMP 0xb1600))) $;
	Move (V_TEMP 0xb1700) (BinOp OP_EQ (Word 0x2 8) (Word 0x2 8)) $;
	Move (V_TEMP 0xb1780) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1700))) $;
	Move (V_TEMP 0xb1800) (BinOp OP_TIMES (Var (V_TEMP 0xb1780)) (Var (V_TEMP 0xbb000))) $;
	Move (V_TEMP 0xb1880) (BinOp OP_PLUS (Var (V_TEMP 0xb1680)) (Var (V_TEMP 0xb1800))) $;
	Move (V_TEMP 0xb1900) (BinOp OP_EQ (Word 0x2 8) (Word 0x3 8)) $;
	Move (V_TEMP 0xb1980) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb1900))) $;
	Move (V_TEMP 0xb1a00) (BinOp OP_TIMES (Var (V_TEMP 0xb1980)) (Var (V_TEMP 0xbb080))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_PLUS (Var (V_TEMP 0xb1880)) (Var (V_TEMP 0xb1a00)))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123d5f: PSLLD XMM2,0x18 *)
(*    1195359: PSLLD XMM2,0x18 *)
| 0x123d5f => Some (5,
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 31 0 (Var R_YMM2)) (Word 0x18 32))) (Word 0 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 63 32 (Var R_YMM2)) (Word 0x18 32))) (Word 32 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 95 64 (Var R_YMM2)) (Word 0x18 32))) (Word 64 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_YMM2 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_LSHIFT (Extract 127 96 (Var R_YMM2)) (Word 0x18 32))) (Word 96 256)) (BinOp OP_AND (Var R_YMM2) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123d64: PSRLD XMM0,0x8 *)
(*    1195364: PSRLD XMM0,0x8 *)
| 0x123d64 => Some (5,
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 31 0 (Var R_YMM0)) (Word 0x8 32))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000 256))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 63 32 (Var R_YMM0)) (Word 0x8 32))) (Word 32 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFF 256))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 95 64 (Var R_YMM0)) (Word 0x8 32))) (Word 64 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_RSHIFT (Extract 127 96 (Var R_YMM0)) (Word 0x8 32))) (Word 96 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00123d69: POR XMM0,XMM2 *)
(*    1195369: POR XMM0,XMM2 *)
| 0x123d69 => Some (4,
	Move R_YMM0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (BinOp OP_OR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM2)))) (Word 0 256)) (BinOp OP_AND (Var R_YMM0) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000 256)))
)

(* 0x00123d6d: MOVUPS xmmword ptr [RDX + -0x10],XMM0 *)
(*    1195373: MOVUPS xmmword ptr [RDX + -0x10],XMM0 *)
| 0x123d6d => Some (4,
	Move (V_TEMP 0x4780) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff0 64)) $;
	Move (V_TEMP 0x6b80) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x4780)) (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0x6b80))) LittleE 16)
)

(* 0x00123d71: CMP RAX,RCX *)
(*    1195377: CMP RAX,RCX *)
| 0x123d71 => Some (3,
	Move (V_TEMP 0x3f000) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x3f000)) (Var R_RCX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x3f000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x3f100) (BinOp OP_MINUS (Var (V_TEMP 0x3f000)) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x3f100)) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x3f100)) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x3f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x00123d74: JNZ 0x00123d40 *)
(*    1195380: JNZ 0x00123d40 *)
| 0x123d74 => Some (2,
	Move (V_TEMP 0x12780) (UnOp OP_NOT (Var R_ZF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x12780))) (
		Jmp (Word 0x123d40 64)
	) (* else *) (
		Nop
	)
)

(* 0x00123d76: JMP 0x00123bf6 *)
(*    1195382: JMP 0x00123bf6 *)
| 0x123d76 => Some (5,
	Jmp (Word 0x123bf6 64)
)

(* 0x00123d7b: MOV RAX,RDI *)
(*    1195387: MOV RAX,RDI *)
| 0x123d7b => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0x00123d7e: JMP 0x00123c1d *)
(*    1195390: JMP 0x00123c1d *)
| 0x123d7e => Some (5,
	Jmp (Word 0x123c1d 64)
)

(* 0x00123d83: MOV RDI,RAX *)
(*    1195395: MOV RDI,RAX *)
| 0x123d83 => Some (3,
	Move R_RDI (Var R_RAX)
)

(* 0x00123d86: JMP 0x00123c35 *)
(*    1195398: JMP 0x00123c35 *)
| 0x123d86 => Some (5,
	Jmp (Word 0x123c35 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx memcpy_amd64.
Proof. Picinae_typecheck. Qed.
