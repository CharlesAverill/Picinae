(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: FUN_001cfa40
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strspn_generic_amd64 : program := fun _ a => match a with

(* 0x001cfa40: ENDBR64 *)
(*    1899072: ENDBR64 *)
| 0x1cfa40 => Some (4,
	Nop
)

(* 0x001cfa44: PUSH RBP *)
(*    1899076: PUSH RBP *)
| 0x1cfa44 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001cfa45: MOV RBP,RSP *)
(*    1899077: MOV RBP,RSP *)
| 0x1cfa45 => Some (3,
	Move R_RBP (Var R_RSP)
)

(* 0x001cfa48: SUB RSP,0x110 *)
(*    1899080: SUB RSP,0x110 *)
| 0x1cfa48 => Some (7,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSP) (Word 0x110 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSP) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSP) (Word 0x110 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSP) (Word 0x110 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x110 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x110 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSP) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSP) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSP) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfa4f: MOV RAX,qword ptr FS:[0x28] *)
(*    1899087: MOV RAX,qword ptr FS:[0x28] *)
| 0x1cfa4f => Some (9,
	Move (V_TEMP 0xc900) (BinOp OP_PLUS (Var R_FS_BASE) (Word 0x28 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0xc900)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0x001cfa58: MOV qword ptr [RBP + -0x8],RAX *)
(*    1899096: MOV qword ptr [RBP + -0x8],RAX *)
| 0x1cfa58 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xfffffffffffffff8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001cfa5c: XOR EAX,EAX *)
(*    1899100: XOR EAX,EAX *)
| 0x1cfa5c => Some (2,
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

(* 0x001cfa5e: MOVZX EAX,byte ptr [RSI] *)
(*    1899102: MOVZX EAX,byte ptr [RSI] *)
| 0x1cfa5e => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001cfa61: TEST AL,AL *)
(*    1899105: TEST AL,AL *)
| 0x1cfa61 => Some (2,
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

(* 0x001cfa63: JZ 0x001cfbc0 *)
(*    1899107: JZ 0x001cfbc0 *)
| 0x1cfa63 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x1cfbc0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfa69: CMP byte ptr [RSI + 0x1],0x0 *)
(*    1899113: CMP byte ptr [RSI + 0x1],0x0 *)
| 0x1cfa69 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x1 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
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

(* 0x001cfa6d: JZ 0x001cfbe0 *)
(*    1899117: JZ 0x001cfbe0 *)
| 0x1cfa6d => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x1cfbe0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfa73: PXOR XMM0,XMM0 *)
(*    1899123: PXOR XMM0,XMM0 *)
| 0x1cfa73 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM0))))
)

(* 0x001cfa77: LEA RDX,[RBP + -0x110] *)
(*    1899127: LEA RDX,[RBP + -0x110] *)
| 0x1cfa77 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RBP) (Word 0xfffffffffffffef0 64)) $;
	Move R_RDX (Var (V_TEMP 0x9100))
)

(* 0x001cfa7e: MOVAPS xmmword ptr [RBP + -0x110],XMM0 *)
(*    1899134: MOVAPS xmmword ptr [RBP + -0x110],XMM0 *)
| 0x1cfa7e => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RBP) (Word 0xfffffffffffffef0 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfa85: MOVAPS xmmword ptr [RBP + -0x100],XMM0 *)
(*    1899141: MOVAPS xmmword ptr [RBP + -0x100],XMM0 *)
| 0x1cfa85 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffff00 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfa8c: MOVAPS xmmword ptr [RBP + -0xf0],XMM0 *)
(*    1899148: MOVAPS xmmword ptr [RBP + -0xf0],XMM0 *)
| 0x1cfa8c => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffff10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfa93: MOVAPS xmmword ptr [RBP + -0xe0],XMM0 *)
(*    1899155: MOVAPS xmmword ptr [RBP + -0xe0],XMM0 *)
| 0x1cfa93 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffff20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfa9a: MOVAPS xmmword ptr [RBP + -0xd0],XMM0 *)
(*    1899162: MOVAPS xmmword ptr [RBP + -0xd0],XMM0 *)
| 0x1cfa9a => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffff30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfaa1: MOVAPS xmmword ptr [RBP + -0xc0],XMM0 *)
(*    1899169: MOVAPS xmmword ptr [RBP + -0xc0],XMM0 *)
| 0x1cfaa1 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffff40 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfaa8: MOVAPS xmmword ptr [RBP + -0xb0],XMM0 *)
(*    1899176: MOVAPS xmmword ptr [RBP + -0xb0],XMM0 *)
| 0x1cfaa8 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffff50 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfaaf: MOVAPS xmmword ptr [RBP + -0xa0],XMM0 *)
(*    1899183: MOVAPS xmmword ptr [RBP + -0xa0],XMM0 *)
| 0x1cfaaf => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffff60 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfab6: MOVAPS xmmword ptr [RBP + -0x90],XMM0 *)
(*    1899190: MOVAPS xmmword ptr [RBP + -0x90],XMM0 *)
| 0x1cfab6 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffff70 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfabd: MOVAPS xmmword ptr [RBP + -0x80],XMM0 *)
(*    1899197: MOVAPS xmmword ptr [RBP + -0x80],XMM0 *)
| 0x1cfabd => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffff80 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfac1: MOVAPS xmmword ptr [RBP + -0x70],XMM0 *)
(*    1899201: MOVAPS xmmword ptr [RBP + -0x70],XMM0 *)
| 0x1cfac1 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffff90 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfac5: MOVAPS xmmword ptr [RBP + -0x60],XMM0 *)
(*    1899205: MOVAPS xmmword ptr [RBP + -0x60],XMM0 *)
| 0x1cfac5 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffa0 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfac9: MOVAPS xmmword ptr [RBP + -0x50],XMM0 *)
(*    1899209: MOVAPS xmmword ptr [RBP + -0x50],XMM0 *)
| 0x1cfac9 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffb0 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfacd: MOVAPS xmmword ptr [RBP + -0x40],XMM0 *)
(*    1899213: MOVAPS xmmword ptr [RBP + -0x40],XMM0 *)
| 0x1cfacd => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffc0 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfad1: MOVAPS xmmword ptr [RBP + -0x30],XMM0 *)
(*    1899217: MOVAPS xmmword ptr [RBP + -0x30],XMM0 *)
| 0x1cfad1 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffd0 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfad5: MOVAPS xmmword ptr [RBP + -0x20],XMM0 *)
(*    1899221: MOVAPS xmmword ptr [RBP + -0x20],XMM0 *)
| 0x1cfad5 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffe0 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001cfad9: NOP dword ptr [RAX] *)
(*    1899225: NOP dword ptr [RAX] *)
| 0x1cfad9 => Some (7,
	Nop
)

(* 0x001cfae0: MOVZX EAX,AL *)
(*    1899232: MOVZX EAX,AL *)
| 0x1cfae0 => Some (3,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Extract 7 0 (Var R_RAX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001cfae3: ADD RSI,0x1 *)
(*    1899235: ADD RSI,0x1 *)
| 0x1cfae3 => Some (4,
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

(* 0x001cfae7: MOV byte ptr [RDX + RAX*0x1],0x1 *)
(*    1899239: MOV byte ptr [RDX + RAX*0x1],0x1 *)
| 0x1cfae7 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDX) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd200) (Word 0x1 8) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9500)) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001cfaeb: MOVZX EAX,byte ptr [RSI] *)
(*    1899243: MOVZX EAX,byte ptr [RSI] *)
| 0x1cfaeb => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001cfaee: TEST AL,AL *)
(*    1899246: TEST AL,AL *)
| 0x1cfaee => Some (2,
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

(* 0x001cfaf0: JNZ 0x001cfae0 *)
(*    1899248: JNZ 0x001cfae0 *)
| 0x1cfaf0 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1cfae0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfaf2: MOVZX EAX,byte ptr [RDI] *)
(*    1899250: MOVZX EAX,byte ptr [RDI] *)
| 0x1cfaf2 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RDI) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001cfaf5: CMP byte ptr [RBP + RAX*0x1 + -0x110],0x0 *)
(*    1899253: CMP byte ptr [RBP + RAX*0x1 + -0x110],0x0 *)
| 0x1cfaf5 => Some (8,
	Move (V_TEMP 0xa700) (BinOp OP_PLUS (Word 0xfffffffffffffef0 64) (Var R_RBP)) $;
	Move (V_TEMP 0xa800) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xaa00) (BinOp OP_PLUS (Var (V_TEMP 0xa700)) (Var (V_TEMP 0xa800))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xaa00)) LittleE 1) $;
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

(* 0x001cfafd: JZ 0x001cfbc0 *)
(*    1899261: JZ 0x001cfbc0 *)
| 0x1cfafd => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x1cfbc0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfb03: MOVZX ECX,byte ptr [RDI + 0x1] *)
(*    1899267: MOVZX ECX,byte ptr [RDI + 0x1] *)
| 0x1cfb03 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001cfb07: MOV EAX,0x1 *)
(*    1899271: MOV EAX,0x1 *)
| 0x1cfb07 => Some (5,
	Move R_RAX (Word 0x1 64)
)

(* 0x001cfb0c: CMP byte ptr [RBP + RCX*0x1 + -0x110],0x0 *)
(*    1899276: CMP byte ptr [RBP + RCX*0x1 + -0x110],0x0 *)
| 0x1cfb0c => Some (8,
	Move (V_TEMP 0xa700) (BinOp OP_PLUS (Word 0xfffffffffffffef0 64) (Var R_RBP)) $;
	Move (V_TEMP 0xa800) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xaa00) (BinOp OP_PLUS (Var (V_TEMP 0xa700)) (Var (V_TEMP 0xa800))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xaa00)) LittleE 1) $;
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

(* 0x001cfb14: JZ 0x001cfbc2 *)
(*    1899284: JZ 0x001cfbc2 *)
| 0x1cfb14 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x1cfbc2 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfb1a: MOVZX ECX,byte ptr [RDI + 0x2] *)
(*    1899290: MOVZX ECX,byte ptr [RDI + 0x2] *)
| 0x1cfb1a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x2 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001cfb1e: MOV EAX,0x2 *)
(*    1899294: MOV EAX,0x2 *)
| 0x1cfb1e => Some (5,
	Move R_RAX (Word 0x2 64)
)

(* 0x001cfb23: CMP byte ptr [RBP + RCX*0x1 + -0x110],0x0 *)
(*    1899299: CMP byte ptr [RBP + RCX*0x1 + -0x110],0x0 *)
| 0x1cfb23 => Some (8,
	Move (V_TEMP 0xa700) (BinOp OP_PLUS (Word 0xfffffffffffffef0 64) (Var R_RBP)) $;
	Move (V_TEMP 0xa800) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xaa00) (BinOp OP_PLUS (Var (V_TEMP 0xa700)) (Var (V_TEMP 0xa800))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xaa00)) LittleE 1) $;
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

(* 0x001cfb2b: JZ 0x001cfbc2 *)
(*    1899307: JZ 0x001cfbc2 *)
| 0x1cfb2b => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x1cfbc2 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfb31: MOVZX ECX,byte ptr [RDI + 0x3] *)
(*    1899313: MOVZX ECX,byte ptr [RDI + 0x3] *)
| 0x1cfb31 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x3 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001cfb35: MOV EAX,0x3 *)
(*    1899317: MOV EAX,0x3 *)
| 0x1cfb35 => Some (5,
	Move R_RAX (Word 0x3 64)
)

(* 0x001cfb3a: CMP byte ptr [RBP + RCX*0x1 + -0x110],0x0 *)
(*    1899322: CMP byte ptr [RBP + RCX*0x1 + -0x110],0x0 *)
| 0x1cfb3a => Some (8,
	Move (V_TEMP 0xa700) (BinOp OP_PLUS (Word 0xfffffffffffffef0 64) (Var R_RBP)) $;
	Move (V_TEMP 0xa800) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xaa00) (BinOp OP_PLUS (Var (V_TEMP 0xa700)) (Var (V_TEMP 0xa800))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xaa00)) LittleE 1) $;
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

(* 0x001cfb42: JZ 0x001cfbc2 *)
(*    1899330: JZ 0x001cfbc2 *)
| 0x1cfb42 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1cfbc2 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfb44: MOV RAX,RDI *)
(*    1899332: MOV RAX,RDI *)
| 0x1cfb44 => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0x001cfb47: AND RAX,-0x4 *)
(*    1899335: AND RAX,-0x4 *)
| 0x1cfb47 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_AND (Var R_RAX) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfb4b: NOP word ptr [RAX + RAX*0x1] *)
(*    1899339: NOP word ptr [RAX + RAX*0x1] *)
| 0x1cfb4b => Some (9,
	Move (V_TEMP 0xab00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xad00) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xab00)))
)

(* 0x001cfb54: NOP dword ptr CS:[RAX + RAX*0x1] *)
(*    1899348: NOP dword ptr CS:[RAX + RAX*0x1] *)
| 0x1cfb54 => Some (11,
	Move (V_TEMP 0xab00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xad00) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xab00)))
)

(* 0x001cfb5f: NOP dword ptr CS:[RAX + RAX*0x1] *)
(*    1899359: NOP dword ptr CS:[RAX + RAX*0x1] *)
| 0x1cfb5f => Some (11,
	Move (V_TEMP 0xab00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xad00) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xab00)))
)

(* 0x001cfb6a: NOP dword ptr CS:[RAX + RAX*0x1] *)
(*    1899370: NOP dword ptr CS:[RAX + RAX*0x1] *)
| 0x1cfb6a => Some (11,
	Move (V_TEMP 0xab00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xad00) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xab00)))
)

(* 0x001cfb75: NOP dword ptr CS:[RAX + RAX*0x1] *)
(*    1899381: NOP dword ptr CS:[RAX + RAX*0x1] *)
| 0x1cfb75 => Some (11,
	Move (V_TEMP 0xab00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xad00) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xab00)))
)

(* 0x001cfb80: MOVZX ECX,byte ptr [RAX + 0x4] *)
(*    1899392: MOVZX ECX,byte ptr [RAX + 0x4] *)
| 0x1cfb80 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x4 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001cfb84: MOVZX ESI,byte ptr [RAX + 0x6] *)
(*    1899396: MOVZX ESI,byte ptr [RAX + 0x6] *)
| 0x1cfb84 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x6 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x001cfb88: ADD RAX,0x4 *)
(*    1899400: ADD RAX,0x4 *)
| 0x1cfb88 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x4 64)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x4 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x4 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfb8c: MOVZX R8D,byte ptr [RAX + 0x1] *)
(*    1899404: MOVZX R8D,byte ptr [RAX + 0x1] *)
| 0x1cfb8c => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8)))
)

(* 0x001cfb91: MOVZX R9D,byte ptr [RAX + 0x3] *)
(*    1899409: MOVZX R9D,byte ptr [RAX + 0x3] *)
| 0x1cfb91 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x3 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9)))
)

(* 0x001cfb96: MOVZX ECX,byte ptr [RDX + RCX*0x1] *)
(*    1899414: MOVZX ECX,byte ptr [RDX + RCX*0x1] *)
| 0x1cfb96 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDX) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001cfb9a: MOVZX ESI,byte ptr [RDX + RSI*0x1] *)
(*    1899418: MOVZX ESI,byte ptr [RDX + RSI*0x1] *)
| 0x1cfb9a => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RSI) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDX) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x001cfb9e: MOVZX R10D,byte ptr [RDX + R8*0x1] *)
(*    1899422: MOVZX R10D,byte ptr [RDX + R8*0x1] *)
| 0x1cfb9e => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_R8) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDX) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_R10 (Concat (Extract 63 32 (Var R_R10)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_R10 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R10)))
)

(* 0x001cfba3: MOVZX R11D,byte ptr [RDX + R9*0x1] *)
(*    1899427: MOVZX R11D,byte ptr [RDX + R9*0x1] *)
| 0x1cfba3 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_R9) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDX) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_R11 (Concat (Extract 63 32 (Var R_R11)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_R11 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R11)))
)

(* 0x001cfba8: AND R10D,ECX *)
(*    1899432: AND R10D,ECX *)
| 0x1cfba8 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R10 (Concat (Extract 63 32 (Var R_R10)) (BinOp OP_AND (Extract 31 0 (Var R_R10)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_R10 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R10))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R10)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R10)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R10)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfbab: AND R11D,ESI *)
(*    1899435: AND R11D,ESI *)
| 0x1cfbab => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R11 (Concat (Extract 63 32 (Var R_R11)) (BinOp OP_AND (Extract 31 0 (Var R_R11)) (Extract 31 0 (Var R_RSI)))) $;
	Move R_R11 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R11))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R11)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R11)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R11)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfbae: TEST R11B,R10B *)
(*    1899438: TEST R11B,R10B *)
| 0x1cfbae => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_R11)) (Extract 7 0 (Var R_R10))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfbb1: JNZ 0x001cfb80 *)
(*    1899441: JNZ 0x001cfb80 *)
| 0x1cfbb1 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1cfb80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfbb3: SUB RAX,RDI *)
(*    1899443: SUB RAX,RDI *)
| 0x1cfbb3 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfbb6: TEST R10B,R10B *)
(*    1899446: TEST R10B,R10B *)
| 0x1cfbb6 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_R10)) (Extract 7 0 (Var R_R10))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfbb9: JNZ 0x001cfbd8 *)
(*    1899449: JNZ 0x001cfbd8 *)
| 0x1cfbb9 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1cfbd8 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfbbb: ADD RAX,RCX *)
(*    1899451: ADD RAX,RCX *)
| 0x1cfbbb => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Var R_RCX)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfbbe: JMP 0x001cfbc2 *)
(*    1899454: JMP 0x001cfbc2 *)
| 0x1cfbbe => Some (2,
	Jmp (Word 0x1cfbc2 64)
)

(* 0x001cfbc0: XOR EAX,EAX *)
(*    1899456: XOR EAX,EAX *)
| 0x1cfbc0 => Some (2,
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

(* 0x001cfbc2: MOV RDX,qword ptr [RBP + -0x8] *)
(*    1899458: MOV RDX,qword ptr [RBP + -0x8] *)
| 0x1cfbc2 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xfffffffffffffff8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0x001cfbc6: SUB RDX,qword ptr FS:[0x28] *)
(*    1899462: SUB RDX,qword ptr FS:[0x28] *)
| 0x1cfbc6 => Some (9,
	Move (V_TEMP 0xc900) (BinOp OP_PLUS (Var R_FS_BASE) (Word 0x28 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0xc900)) LittleE 8) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var (V_TEMP 0x23e00))))) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0xc900)) LittleE 8) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x23e00))) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x23e00))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x23e00)) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0xc900)) LittleE 8) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x23e00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfbcf: JNZ 0x001cfc00 *)
(*    1899471: JNZ 0x001cfc00 *)
| 0x1cfbcf => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1cfc00 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfbd1: LEAVE *)
(*    1899473: LEAVE *)
| 0x1cfbd1 => Some (1,
	Move R_RSP (Var R_RBP) $;
	Move R_RBP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64))
)

(* 0x001cfbd2: RET *)
(*    1899474: RET *)
| 0x1cfbd2 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001cfbd8: LEA RAX,[RAX + RSI*0x1 + 0x2] *)
(*    1899480: LEA RAX,[RAX + RSI*0x1 + 0x2] *)
| 0x1cfbd8 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x2 64) (Var R_RAX)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RSI) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RAX (Var (V_TEMP 0xa100))
)

(* 0x001cfbdd: JMP 0x001cfbc2 *)
(*    1899485: JMP 0x001cfbc2 *)
| 0x1cfbdd => Some (2,
	Jmp (Word 0x1cfbc2 64)
)

(* 0x001cfbe0: CMP AL,byte ptr [RDI] *)
(*    1899488: CMP AL,byte ptr [RDI] *)
| 0x1cfbe0 => Some (2,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RDI) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RAX)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RAX)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfbe2: JNZ 0x001cfbc0 *)
(*    1899490: JNZ 0x001cfbc0 *)
| 0x1cfbe2 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1cfbc0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfbe4: MOV RDX,RDI *)
(*    1899492: MOV RDX,RDI *)
| 0x1cfbe4 => Some (3,
	Move R_RDX (Var R_RDI)
)

(* 0x001cfbe7: NOP *)
(*    1899495: NOP *)
| 0x1cfbe7 => Some (1,
	Nop
)

(* 0x001cfbe8: NOP dword ptr [RAX + RAX*0x1] *)
(*    1899496: NOP dword ptr [RAX + RAX*0x1] *)
| 0x1cfbe8 => Some (8,
	Move (V_TEMP 0xab00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xad00) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xab00)))
)

(* 0x001cfbf0: ADD RDX,0x1 *)
(*    1899504: ADD RDX,0x1 *)
| 0x1cfbf0 => Some (4,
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

(* 0x001cfbf4: CMP AL,byte ptr [RDX] *)
(*    1899508: CMP AL,byte ptr [RDX] *)
| 0x1cfbf4 => Some (2,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RDX) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RAX)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RAX)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfbf6: JZ 0x001cfbf0 *)
(*    1899510: JZ 0x001cfbf0 *)
| 0x1cfbf6 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1cfbf0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cfbf8: MOV RAX,RDX *)
(*    1899512: MOV RAX,RDX *)
| 0x1cfbf8 => Some (3,
	Move R_RAX (Var R_RDX)
)

(* 0x001cfbfb: SUB RAX,RDI *)
(*    1899515: SUB RAX,RDI *)
| 0x1cfbfb => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cfbfe: JMP 0x001cfbc2 *)
(*    1899518: JMP 0x001cfbc2 *)
| 0x1cfbfe => Some (2,
	Jmp (Word 0x1cfbc2 64)
)

(* 0x001cfc00: CALL 0x00249db0 *)
(*    1899520: CALL 0x00249db0 *)
| 0x1cfc00 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0x1cfc05 64) LittleE 8) $;
	Jmp (Word 0x249db0 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx strspn_generic_amd64.
Proof. Picinae_typecheck. Qed.
