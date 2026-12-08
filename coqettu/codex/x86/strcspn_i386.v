(* Automatically generated with pcode2coq
arch: i386
file: ld-musl-i386.so.1
SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
function: strcspn
*)

Require Import Picinae_i386.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strcspn_i386 : program := fun _ a => match a with

(* 0x0003f440: PUSH ESI *)
(*     259136: PUSH ESI *)
| 0x3f440 => Some (1,
	Move (V_TEMP 0x20a80) (Var R_ESI) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x0003f441: PUSH EBX *)
(*     259137: PUSH EBX *)
| 0x3f441 => Some (1,
	Move (V_TEMP 0x20a80) (Var R_EBX) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x0003f442: CALL 0x0004a842 *)
(*     259138: CALL 0x0004a842 *)
| 0x3f442 => Some (5,
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Word 0x3f447 32)) LittleE 4) $;
	Jmp (Word 0x4a842 32)
)

(* 0x0003f447: ADD EBX,0x75b55 *)
(*     259143: ADD EBX,0x75b55 *)
| 0x3f447 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_EBX) (Word 0x75b55 32)) (Var R_EBX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_EBX) (Word 0x75b55 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EBX) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EBX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x75b55 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_EBX (BinOp OP_PLUS (Var R_EBX) (Word 0x75b55 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EBX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EBX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EBX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f44d: SUB ESP,0x24 *)
(*     259149: SUB ESP,0x24 *)
| 0x3f44d => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_ESP) (Word 0x24 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ESP) (Word 0x24 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ESP) (Word 0x24 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x24 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x24 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ESP) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ESP) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ESP) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f450: MOV ESI,dword ptr [ESP + 0x34] *)
(*     259152: MOV ESI,dword ptr [ESP + 0x34] *)
| 0x3f450 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x34 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_ESI (Var (V_TEMP 0xb900))
)

(* 0x0003f454: MOVSX EAX,byte ptr [ESI] *)
(*     259156: MOVSX EAX,byte ptr [ESI] *)
| 0x3f454 => Some (3,
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var R_ESI) LittleE 1) $;
	Move R_EAX (Cast CAST_SIGNED 32 (Var (V_TEMP 0xb800)))
)

(* 0x0003f457: TEST AL,AL *)
(*     259159: TEST AL,AL *)
| 0x3f457 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x57000) (BinOp OP_AND (Extract 7 0 (Var R_EAX)) (Extract 7 0 (Var R_EAX))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x57000)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x57000)) (Word 0x0 8))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x57000)) (Word 0xff 8)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f459: JZ 0x0003f461 *)
(*     259161: JZ 0x0003f461 *)
| 0x3f459 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x3f461 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f45b: CMP byte ptr [ESI + 0x1],0x0 *)
(*     259163: CMP byte ptr [ESI + 0x1],0x0 *)
| 0x3f45b => Some (4,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_ESI) (Word 0x1 32)) $;
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var (V_TEMP 0x3300)) LittleE 1) $;
	Move (V_TEMP 0x32a80) (Var (V_TEMP 0xb800)) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x32a80)) (Word 0x0 8))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x32a80)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x32a80)) (Word 0x0 8)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x32a80)) (Word 0x0 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x32b80) (BinOp OP_MINUS (Var (V_TEMP 0x32a80)) (Word 0x0 8)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x32b80)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x32b80)) (Word 0x0 8))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x32b80)) (Word 0xff 8)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f45f: JNZ 0x0003f47b *)
(*     259167: JNZ 0x0003f47b *)
| 0x3f45f => Some (2,
	Move (V_TEMP 0xbe00) (UnOp OP_NOT (Var R_ZF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xbe00))) (
		Jmp (Word 0x3f47b 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f461: SUB ESP,0x8 *)
(*     259169: SUB ESP,0x8 *)
| 0x3f461 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_ESP) (Word 0x8 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ESP) (Word 0x8 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ESP) (Word 0x8 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x8 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ESP) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ESP) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ESP) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f464: PUSH EAX *)
(*     259172: PUSH EAX *)
| 0x3f464 => Some (1,
	Move (V_TEMP 0x20a80) (Var R_EAX) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x0003f465: PUSH dword ptr [ESP + 0x3c] *)
(*     259173: PUSH dword ptr [ESP + 0x3c] *)
| 0x3f465 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x3c 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move (V_TEMP 0x20a80) (Var (V_TEMP 0xb900)) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x0003f469: CALL 0x00031400 *)
(*     259177: CALL 0x00031400 *)
| 0x3f469 => Some (5,
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Word 0x3f46e 32)) LittleE 4) $;
	Jmp (Word 0x31400 32)
)

(* 0x0003f46e: SUB EAX,dword ptr [ESP + 0x40] *)
(*     259182: SUB EAX,dword ptr [ESP + 0x40] *)
| 0x3f46e => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x40 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_EAX) (Var (V_TEMP 0xb900)))) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EAX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_EAX) (Var (V_TEMP 0xb900))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_EAX) (Var (V_TEMP 0xb900))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xb900)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (BinOp OP_MINUS (Var R_EAX) (Var (V_TEMP 0xb900))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EAX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EAX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EAX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f472: ADD ESP,0x10 *)
(*     259186: ADD ESP,0x10 *)
| 0x3f472 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_ESP) (Word 0x10 32)) (Var R_ESP))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_ESP) (Word 0x10 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x10 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ESP) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ESP) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ESP) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f475: ADD ESP,0x24 *)
(*     259189: ADD ESP,0x24 *)
| 0x3f475 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_ESP) (Word 0x24 32)) (Var R_ESP))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_ESP) (Word 0x24 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x24 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x24 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ESP) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ESP) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ESP) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f478: POP EBX *)
(*     259192: POP EBX *)
| 0x3f478 => Some (1,
	Move (V_TEMP 0x43980) (Word 0x0 32) $;
	Move (V_TEMP 0x43980) (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Move R_EBX (Var (V_TEMP 0x43980))
)

(* 0x0003f479: POP ESI *)
(*     259193: POP ESI *)
| 0x3f479 => Some (1,
	Move (V_TEMP 0x43980) (Word 0x0 32) $;
	Move (V_TEMP 0x43980) (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Move R_ESI (Var (V_TEMP 0x43980))
)

(* 0x0003f47a: RET *)
(*     259194: RET *)
| 0x3f47a => Some (1,
	Move R_EIP (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Jmp (Var R_EIP)
)

(* 0x0003f47b: SUB ESP,0x4 *)
(*     259195: SUB ESP,0x4 *)
| 0x3f47b => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_ESP) (Word 0x4 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ESP) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ESP) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ESP) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f47e: PUSH 0x20 *)
(*     259198: PUSH 0x20 *)
| 0x3f47e => Some (2,
	Move (V_TEMP 0x43d80) (Word 0x20 32) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x43d80))) LittleE 4)
)

(* 0x0003f480: PUSH 0x0 *)
(*     259200: PUSH 0x0 *)
| 0x3f480 => Some (2,
	Move (V_TEMP 0x43d80) (Word 0x0 32) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x43d80))) LittleE 4)
)

(* 0x0003f482: LEA EAX,[ESP + 0xc] *)
(*     259202: LEA EAX,[ESP + 0xc] *)
| 0x3f482 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0xc 32) (Var R_ESP)) $;
	Move R_EAX (Var (V_TEMP 0x3b00))
)

(* 0x0003f486: PUSH EAX *)
(*     259206: PUSH EAX *)
| 0x3f486 => Some (1,
	Move (V_TEMP 0x20a80) (Var R_EAX) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x0003f487: CALL 0x00075e19 *)
(*     259207: CALL 0x00075e19 *)
| 0x3f487 => Some (5,
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Word 0x3f48c 32)) LittleE 4) $;
	Jmp (Word 0x75e19 32)
)

(* 0x0003f48c: ADD ESP,0x10 *)
(*     259212: ADD ESP,0x10 *)
| 0x3f48c => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_ESP) (Word 0x10 32)) (Var R_ESP))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_ESP) (Word 0x10 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x10 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ESP) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ESP) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ESP) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f48f: NOP *)
(*     259215: NOP *)
| 0x3f48f => Some (1,
	Nop
)

(* 0x0003f490: LEA ESI,[ESI] *)
(*     259216: LEA ESI,[ESI] *)
| 0x3f490 => Some (8,
	Move R_ESI (Var R_ESI)
)

(* 0x0003f498: LEA ESI,[ESI] *)
(*     259224: LEA ESI,[ESI] *)
| 0x3f498 => Some (8,
	Move R_ESI (Var R_ESI)
)

(* 0x0003f4a0: MOVZX ECX,byte ptr [ESI] *)
(*     259232: MOVZX ECX,byte ptr [ESI] *)
| 0x3f4a0 => Some (3,
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var R_ESI) LittleE 1) $;
	Move R_ECX (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb800)))
)

(* 0x0003f4a3: TEST CL,CL *)
(*     259235: TEST CL,CL *)
| 0x3f4a3 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x57000) (BinOp OP_AND (Extract 7 0 (Var R_ECX)) (Extract 7 0 (Var R_ECX))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x57000)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x57000)) (Word 0x0 8))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x57000)) (Word 0xff 8)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f4a5: JZ 0x0003f4e4 *)
(*     259237: JZ 0x0003f4e4 *)
| 0x3f4a5 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x3f4e4 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f4a7: MOV EAX,ECX *)
(*     259239: MOV EAX,ECX *)
| 0x3f4a7 => Some (2,
	Move R_EAX (Var R_ECX)
)

(* 0x0003f4a9: MOV EBX,0x1 *)
(*     259241: MOV EBX,0x1 *)
| 0x3f4a9 => Some (5,
	Move R_EBX (Word 0x1 32)
)

(* 0x0003f4ae: ADD ESI,0x1 *)
(*     259246: ADD ESI,0x1 *)
| 0x3f4ae => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_ESI) (Word 0x1 32)) (Var R_ESI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_ESI) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESI) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESI) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ESI (BinOp OP_PLUS (Var R_ESI) (Word 0x1 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ESI) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ESI) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ESI) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f4b1: SHR AL,0x5 *)
(*     259249: SHR AL,0x5 *)
| 0x3f4b1 => Some (3,
	Move (V_TEMP 0x55180) (BinOp OP_AND (Word 0x5 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0x55200) (Extract 7 0 (Var R_EAX)) $;
	Move R_EAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 32 (BinOp OP_RSHIFT (Extract 7 0 (Var R_EAX)) (Cast CAST_LOW 8 (Var (V_TEMP 0x55180))))) (Word 0 32)) (BinOp OP_AND (Var R_EAX) (Word 0xFFFFFF00 32))) $;
	Move (V_TEMP 0x28100) (BinOp OP_NEQ (Var (V_TEMP 0x55180)) (Word 0x0 32)) $;
	Move (V_TEMP 0x28180) (BinOp OP_MINUS (Var (V_TEMP 0x55180)) (Word 0x1 32)) $;
	Move (V_TEMP 0x28200) (BinOp OP_RSHIFT (Var (V_TEMP 0x55200)) (Cast CAST_LOW 8 (Var (V_TEMP 0x28180)))) $;
	Move (V_TEMP 0x28280) (BinOp OP_AND (Var (V_TEMP 0x28200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x28380) (BinOp OP_NEQ (Var (V_TEMP 0x28280)) (Word 0x0 8)) $;
	Move (V_TEMP 0x28400) (UnOp OP_NOT (Var (V_TEMP 0x28100))) $;
	Move (V_TEMP 0x28480) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28400)) (Var R_CF))) $;
	Move (V_TEMP 0x28500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28100)) (Var (V_TEMP 0x28380)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x28480))) (Cast CAST_LOW 1 (Var (V_TEMP 0x28500)))))) $;
	Move (V_TEMP 0x28680) (BinOp OP_EQ (Var (V_TEMP 0x55180)) (Word 0x1 32)) $;
	Move (V_TEMP 0x28780) (BinOp OP_SLT (Var (V_TEMP 0x55200)) (Word 0x0 8)) $;
	Move (V_TEMP 0x28800) (UnOp OP_NOT (Var (V_TEMP 0x28680))) $;
	Move (V_TEMP 0x28880) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28800)) (Var R_OF))) $;
	Move (V_TEMP 0x28900) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28680)) (Var (V_TEMP 0x28780)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x28880))) (Cast CAST_LOW 1 (Var (V_TEMP 0x28900)))))) $;
	Move (V_TEMP 0x24e80) (BinOp OP_NEQ (Var (V_TEMP 0x55180)) (Word 0x0 32)) $;
	Move (V_TEMP 0x24f80) (BinOp OP_SLT (Extract 7 0 (Var R_EAX)) (Word 0x0 8)) $;
	Move (V_TEMP 0x25000) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25080) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25000)) (Var R_SF))) $;
	Move (V_TEMP 0x25100) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x24f80)))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25080))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25100)))))) $;
	Move (V_TEMP 0x25280) (BinOp OP_EQ (Extract 7 0 (Var R_EAX)) (Word 0x0 8)) $;
	Move (V_TEMP 0x25300) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25300)) (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x25280)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25380))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25400)))))) $;
	Move (V_TEMP 0x25500) (BinOp OP_AND (Extract 7 0 (Var R_EAX)) (Word 0xff 8)) $;
	Move (V_TEMP 0x25580) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x25500)))) $;
	Move (V_TEMP 0x25600) (BinOp OP_AND (Var (V_TEMP 0x25580)) (Word 0x1 8)) $;
	Move (V_TEMP 0x25700) (BinOp OP_EQ (Var (V_TEMP 0x25600)) (Word 0x0 8)) $;
	Move (V_TEMP 0x25780) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25800) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25780)) (Var R_PF))) $;
	Move (V_TEMP 0x25880) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x25700)))) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25800))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25880))))))
)

(* 0x0003f4b4: SHL EBX,CL *)
(*     259252: SHL EBX,CL *)
| 0x3f4b4 => Some (2,
	Move (V_TEMP 0x52e80) (BinOp OP_AND (Extract 7 0 (Var R_ECX)) (Word 0x1f 8)) $;
	Move (V_TEMP 0x52f00) (Var R_EBX) $;
	Move R_EBX (BinOp OP_LSHIFT (Var R_EBX) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x52e80)))) $;
	Move (V_TEMP 0x27000) (BinOp OP_NEQ (Var (V_TEMP 0x52e80)) (Word 0x0 8)) $;
	Move (V_TEMP 0x27080) (BinOp OP_MINUS (Var (V_TEMP 0x52e80)) (Word 0x1 8)) $;
	Move (V_TEMP 0x27100) (BinOp OP_LSHIFT (Var (V_TEMP 0x52f00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x27080)))) $;
	Move (V_TEMP 0x27200) (BinOp OP_SLT (Var (V_TEMP 0x27100)) (Word 0x0 32)) $;
	Move (V_TEMP 0x27280) (UnOp OP_NOT (Var (V_TEMP 0x27000))) $;
	Move (V_TEMP 0x27300) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27280)) (Var R_CF))) $;
	Move (V_TEMP 0x27380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27000)) (Var (V_TEMP 0x27200)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x27300))) (Cast CAST_LOW 1 (Var (V_TEMP 0x27380)))))) $;
	Move (V_TEMP 0x27500) (BinOp OP_EQ (Var (V_TEMP 0x52e80)) (Word 0x1 8)) $;
	Move (V_TEMP 0x27580) (BinOp OP_SLT (Var R_EBX) (Word 0x0 32)) $;
	Move (V_TEMP 0x27680) (Cast CAST_UNSIGNED 8 (BinOp OP_XOR (Var R_CF) (Var (V_TEMP 0x27580)))) $;
	Move (V_TEMP 0x27700) (UnOp OP_NOT (Var (V_TEMP 0x27500))) $;
	Move (V_TEMP 0x27780) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27700)) (Var R_OF))) $;
	Move (V_TEMP 0x27800) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27500)) (Cast CAST_LOW 1 (Var (V_TEMP 0x27680))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x27780))) (Cast CAST_LOW 1 (Var (V_TEMP 0x27800)))))) $;
	Move (V_TEMP 0x24e80) (BinOp OP_NEQ (Var (V_TEMP 0x52e80)) (Word 0x0 8)) $;
	Move (V_TEMP 0x24f80) (BinOp OP_SLT (Var R_EBX) (Word 0x0 32)) $;
	Move (V_TEMP 0x25000) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25080) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25000)) (Var R_SF))) $;
	Move (V_TEMP 0x25100) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x24f80)))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25080))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25100)))))) $;
	Move (V_TEMP 0x25280) (BinOp OP_EQ (Var R_EBX) (Word 0x0 32)) $;
	Move (V_TEMP 0x25300) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25300)) (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x25280)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25380))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25400)))))) $;
	Move (V_TEMP 0x25500) (BinOp OP_AND (Var R_EBX) (Word 0xff 32)) $;
	Move (V_TEMP 0x25580) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x25500)))) $;
	Move (V_TEMP 0x25600) (BinOp OP_AND (Var (V_TEMP 0x25580)) (Word 0x1 8)) $;
	Move (V_TEMP 0x25700) (BinOp OP_EQ (Var (V_TEMP 0x25600)) (Word 0x0 8)) $;
	Move (V_TEMP 0x25780) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25800) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25780)) (Var R_PF))) $;
	Move (V_TEMP 0x25880) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x25700)))) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25800))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25880))))))
)

(* 0x0003f4b6: MOVZX EAX,AL *)
(*     259254: MOVZX EAX,AL *)
| 0x3f4b6 => Some (3,
	Move R_EAX (Cast CAST_UNSIGNED 32 (Extract 7 0 (Var R_EAX)))
)

(* 0x0003f4b9: OR dword ptr [ESP + EAX*0x4],EBX *)
(*     259257: OR dword ptr [ESP + EAX*0x4],EBX *)
| 0x3f4b9 => Some (3,
	Move (V_TEMP 0x3500) (BinOp OP_TIMES (Var R_EAX) (Word 0x4 32)) $;
	Move (V_TEMP 0x3600) (BinOp OP_PLUS (Var R_ESP) (Var (V_TEMP 0x3500))) $;
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x5180) (Load (Var V_MEM32) (Var (V_TEMP 0x3600)) LittleE 4) $;
	Move (V_TEMP 0x5180) (BinOp OP_OR (Var (V_TEMP 0x5180)) (Var R_EBX)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3600)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4) $;
	Move (V_TEMP 0x5180) (Load (Var V_MEM32) (Var (V_TEMP 0x3600)) LittleE 4) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x5180)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5180) (Load (Var V_MEM32) (Var (V_TEMP 0x3600)) LittleE 4) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x5180)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5180) (Load (Var V_MEM32) (Var (V_TEMP 0x3600)) LittleE 4) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x5180)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f4bc: JMP 0x0003f4a0 *)
(*     259260: JMP 0x0003f4a0 *)
| 0x3f4bc => Some (2,
	Jmp (Word 0x3f4a0 32)
)

(* 0x0003f4c0: ADD EAX,0x1 *)
(*     259264: ADD EAX,0x1 *)
| 0x3f4c0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_EAX) (Word 0x1 32)) (Var R_EAX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_EAX) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EAX) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EAX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_EAX (BinOp OP_PLUS (Var R_EAX) (Word 0x1 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EAX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EAX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EAX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f4c3: MOVZX ECX,byte ptr [EAX] *)
(*     259267: MOVZX ECX,byte ptr [EAX] *)
| 0x3f4c3 => Some (3,
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var R_EAX) LittleE 1) $;
	Move R_ECX (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb800)))
)

(* 0x0003f4c6: TEST CL,CL *)
(*     259270: TEST CL,CL *)
| 0x3f4c6 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x57000) (BinOp OP_AND (Extract 7 0 (Var R_ECX)) (Extract 7 0 (Var R_ECX))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x57000)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x57000)) (Word 0x0 8))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x57000)) (Word 0xff 8)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f4c8: JZ 0x0003f4de *)
(*     259272: JZ 0x0003f4de *)
| 0x3f4c8 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x3f4de 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f4ca: MOV EDX,ECX *)
(*     259274: MOV EDX,ECX *)
| 0x3f4ca => Some (2,
	Move R_EDX (Var R_ECX)
)

(* 0x0003f4cc: SHR DL,0x5 *)
(*     259276: SHR DL,0x5 *)
| 0x3f4cc => Some (3,
	Move (V_TEMP 0x55180) (BinOp OP_AND (Word 0x5 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0x55200) (Extract 7 0 (Var R_EDX)) $;
	Move R_EDX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 32 (BinOp OP_RSHIFT (Extract 7 0 (Var R_EDX)) (Cast CAST_LOW 8 (Var (V_TEMP 0x55180))))) (Word 0 32)) (BinOp OP_AND (Var R_EDX) (Word 0xFFFFFF00 32))) $;
	Move (V_TEMP 0x28100) (BinOp OP_NEQ (Var (V_TEMP 0x55180)) (Word 0x0 32)) $;
	Move (V_TEMP 0x28180) (BinOp OP_MINUS (Var (V_TEMP 0x55180)) (Word 0x1 32)) $;
	Move (V_TEMP 0x28200) (BinOp OP_RSHIFT (Var (V_TEMP 0x55200)) (Cast CAST_LOW 8 (Var (V_TEMP 0x28180)))) $;
	Move (V_TEMP 0x28280) (BinOp OP_AND (Var (V_TEMP 0x28200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x28380) (BinOp OP_NEQ (Var (V_TEMP 0x28280)) (Word 0x0 8)) $;
	Move (V_TEMP 0x28400) (UnOp OP_NOT (Var (V_TEMP 0x28100))) $;
	Move (V_TEMP 0x28480) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28400)) (Var R_CF))) $;
	Move (V_TEMP 0x28500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28100)) (Var (V_TEMP 0x28380)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x28480))) (Cast CAST_LOW 1 (Var (V_TEMP 0x28500)))))) $;
	Move (V_TEMP 0x28680) (BinOp OP_EQ (Var (V_TEMP 0x55180)) (Word 0x1 32)) $;
	Move (V_TEMP 0x28780) (BinOp OP_SLT (Var (V_TEMP 0x55200)) (Word 0x0 8)) $;
	Move (V_TEMP 0x28800) (UnOp OP_NOT (Var (V_TEMP 0x28680))) $;
	Move (V_TEMP 0x28880) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28800)) (Var R_OF))) $;
	Move (V_TEMP 0x28900) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28680)) (Var (V_TEMP 0x28780)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x28880))) (Cast CAST_LOW 1 (Var (V_TEMP 0x28900)))))) $;
	Move (V_TEMP 0x24e80) (BinOp OP_NEQ (Var (V_TEMP 0x55180)) (Word 0x0 32)) $;
	Move (V_TEMP 0x24f80) (BinOp OP_SLT (Extract 7 0 (Var R_EDX)) (Word 0x0 8)) $;
	Move (V_TEMP 0x25000) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25080) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25000)) (Var R_SF))) $;
	Move (V_TEMP 0x25100) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x24f80)))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25080))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25100)))))) $;
	Move (V_TEMP 0x25280) (BinOp OP_EQ (Extract 7 0 (Var R_EDX)) (Word 0x0 8)) $;
	Move (V_TEMP 0x25300) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25300)) (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x25280)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25380))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25400)))))) $;
	Move (V_TEMP 0x25500) (BinOp OP_AND (Extract 7 0 (Var R_EDX)) (Word 0xff 8)) $;
	Move (V_TEMP 0x25580) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x25500)))) $;
	Move (V_TEMP 0x25600) (BinOp OP_AND (Var (V_TEMP 0x25580)) (Word 0x1 8)) $;
	Move (V_TEMP 0x25700) (BinOp OP_EQ (Var (V_TEMP 0x25600)) (Word 0x0 8)) $;
	Move (V_TEMP 0x25780) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25800) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25780)) (Var R_PF))) $;
	Move (V_TEMP 0x25880) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x25700)))) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25800))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25880))))))
)

(* 0x0003f4cf: MOVZX ESI,DL *)
(*     259279: MOVZX ESI,DL *)
| 0x3f4cf => Some (3,
	Move R_ESI (Cast CAST_UNSIGNED 32 (Extract 7 0 (Var R_EDX)))
)

(* 0x0003f4d2: MOV EDX,0x1 *)
(*     259282: MOV EDX,0x1 *)
| 0x3f4d2 => Some (5,
	Move R_EDX (Word 0x1 32)
)

(* 0x0003f4d7: SHL EDX,CL *)
(*     259287: SHL EDX,CL *)
| 0x3f4d7 => Some (2,
	Move (V_TEMP 0x52e80) (BinOp OP_AND (Extract 7 0 (Var R_ECX)) (Word 0x1f 8)) $;
	Move (V_TEMP 0x52f00) (Var R_EDX) $;
	Move R_EDX (BinOp OP_LSHIFT (Var R_EDX) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x52e80)))) $;
	Move (V_TEMP 0x27000) (BinOp OP_NEQ (Var (V_TEMP 0x52e80)) (Word 0x0 8)) $;
	Move (V_TEMP 0x27080) (BinOp OP_MINUS (Var (V_TEMP 0x52e80)) (Word 0x1 8)) $;
	Move (V_TEMP 0x27100) (BinOp OP_LSHIFT (Var (V_TEMP 0x52f00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x27080)))) $;
	Move (V_TEMP 0x27200) (BinOp OP_SLT (Var (V_TEMP 0x27100)) (Word 0x0 32)) $;
	Move (V_TEMP 0x27280) (UnOp OP_NOT (Var (V_TEMP 0x27000))) $;
	Move (V_TEMP 0x27300) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27280)) (Var R_CF))) $;
	Move (V_TEMP 0x27380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27000)) (Var (V_TEMP 0x27200)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x27300))) (Cast CAST_LOW 1 (Var (V_TEMP 0x27380)))))) $;
	Move (V_TEMP 0x27500) (BinOp OP_EQ (Var (V_TEMP 0x52e80)) (Word 0x1 8)) $;
	Move (V_TEMP 0x27580) (BinOp OP_SLT (Var R_EDX) (Word 0x0 32)) $;
	Move (V_TEMP 0x27680) (Cast CAST_UNSIGNED 8 (BinOp OP_XOR (Var R_CF) (Var (V_TEMP 0x27580)))) $;
	Move (V_TEMP 0x27700) (UnOp OP_NOT (Var (V_TEMP 0x27500))) $;
	Move (V_TEMP 0x27780) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27700)) (Var R_OF))) $;
	Move (V_TEMP 0x27800) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27500)) (Cast CAST_LOW 1 (Var (V_TEMP 0x27680))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x27780))) (Cast CAST_LOW 1 (Var (V_TEMP 0x27800)))))) $;
	Move (V_TEMP 0x24e80) (BinOp OP_NEQ (Var (V_TEMP 0x52e80)) (Word 0x0 8)) $;
	Move (V_TEMP 0x24f80) (BinOp OP_SLT (Var R_EDX) (Word 0x0 32)) $;
	Move (V_TEMP 0x25000) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25080) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25000)) (Var R_SF))) $;
	Move (V_TEMP 0x25100) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x24f80)))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25080))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25100)))))) $;
	Move (V_TEMP 0x25280) (BinOp OP_EQ (Var R_EDX) (Word 0x0 32)) $;
	Move (V_TEMP 0x25300) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25300)) (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x25280)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25380))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25400)))))) $;
	Move (V_TEMP 0x25500) (BinOp OP_AND (Var R_EDX) (Word 0xff 32)) $;
	Move (V_TEMP 0x25580) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x25500)))) $;
	Move (V_TEMP 0x25600) (BinOp OP_AND (Var (V_TEMP 0x25580)) (Word 0x1 8)) $;
	Move (V_TEMP 0x25700) (BinOp OP_EQ (Var (V_TEMP 0x25600)) (Word 0x0 8)) $;
	Move (V_TEMP 0x25780) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25800) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25780)) (Var R_PF))) $;
	Move (V_TEMP 0x25880) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x25700)))) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25800))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25880))))))
)

(* 0x0003f4d9: AND EDX,dword ptr [ESP + ESI*0x4] *)
(*     259289: AND EDX,dword ptr [ESP + ESI*0x4] *)
| 0x3f4d9 => Some (3,
	Move (V_TEMP 0x3500) (BinOp OP_TIMES (Var R_ESI) (Word 0x4 32)) $;
	Move (V_TEMP 0x3600) (BinOp OP_PLUS (Var R_ESP) (Var (V_TEMP 0x3500))) $;
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3600)) LittleE 4) $;
	Move R_EDX (BinOp OP_AND (Var R_EDX) (Var (V_TEMP 0xb900))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EDX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EDX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EDX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f4dc: JZ 0x0003f4c0 *)
(*     259292: JZ 0x0003f4c0 *)
| 0x3f4dc => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x3f4c0 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f4de: SUB EAX,dword ptr [ESP + 0x30] *)
(*     259294: SUB EAX,dword ptr [ESP + 0x30] *)
| 0x3f4de => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x30 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_EAX) (Var (V_TEMP 0xb900)))) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EAX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_EAX) (Var (V_TEMP 0xb900))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_EAX) (Var (V_TEMP 0xb900))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xb900)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (BinOp OP_MINUS (Var R_EAX) (Var (V_TEMP 0xb900))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EAX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EAX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EAX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f4e2: JMP 0x0003f475 *)
(*     259298: JMP 0x0003f475 *)
| 0x3f4e2 => Some (2,
	Jmp (Word 0x3f475 32)
)

(* 0x0003f4e4: MOV EAX,dword ptr [ESP + 0x30] *)
(*     259300: MOV EAX,dword ptr [ESP + 0x30] *)
| 0x3f4e4 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x30 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (Var (V_TEMP 0xb900))
)

(* 0x0003f4e8: JMP 0x0003f4c3 *)
(*     259304: JMP 0x0003f4c3 *)
| 0x3f4e8 => Some (2,
	Jmp (Word 0x3f4c3 32)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x86typctx strcspn_i386.
Proof. Picinae_typecheck. Qed.
