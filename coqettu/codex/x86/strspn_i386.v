(* Automatically generated with pcode2coq
arch: i386
file: ld-musl-i386.so.1
SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
function: strspn
*)

Require Import Picinae_i386.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strspn_i386 : program := fun _ a => match a with

(* 0x0003f5c0: PUSH ESI *)
(*     259520: PUSH ESI *)
| 0x3f5c0 => Some (1,
	Move (V_TEMP 0x20a80) (Var R_ESI) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x0003f5c1: XOR EAX,EAX *)
(*     259521: XOR EAX,EAX *)
| 0x3f5c1 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_EAX (BinOp OP_XOR (Var R_EAX) (Var R_EAX)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EAX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EAX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EAX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f5c3: PUSH EBX *)
(*     259523: PUSH EBX *)
| 0x3f5c3 => Some (1,
	Move (V_TEMP 0x20a80) (Var R_EBX) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x0003f5c4: SUB ESP,0x20 *)
(*     259524: SUB ESP,0x20 *)
| 0x3f5c4 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_ESP) (Word 0x20 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ESP) (Word 0x20 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ESP) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x20 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ESP) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ESP) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ESP) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f5c7: MOV EBX,dword ptr [ESP + 0x30] *)
(*     259527: MOV EBX,dword ptr [ESP + 0x30] *)
| 0x3f5c7 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x30 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EBX (Var (V_TEMP 0xb900))
)

(* 0x0003f5cb: MOV dword ptr [ESP + EAX*0x1],0x0 *)
(*     259531: MOV dword ptr [ESP + EAX*0x1],0x0 *)
| 0x3f5cb => Some (7,
	Move (V_TEMP 0x3500) (BinOp OP_TIMES (Var R_EAX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3600) (BinOp OP_PLUS (Var R_ESP) (Var (V_TEMP 0x3500))) $;
	Move (V_TEMP 0x5180) (Word 0x0 32) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3600)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x0003f5d2: MOV dword ptr [ESP + EAX*0x1 + 0x4],0x0 *)
(*     259538: MOV dword ptr [ESP + EAX*0x1 + 0x4],0x0 *)
| 0x3f5d2 => Some (8,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0x4 32) (Var R_ESP)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_EAX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5180) (Word 0x0 32) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x0003f5da: ADD EAX,0x8 *)
(*     259546: ADD EAX,0x8 *)
| 0x3f5da => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_EAX) (Word 0x8 32)) (Var R_EAX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_EAX) (Word 0x8 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EAX) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EAX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_EAX (BinOp OP_PLUS (Var R_EAX) (Word 0x8 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EAX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EAX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EAX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f5dd: CMP EAX,0x20 *)
(*     259549: CMP EAX,0x20 *)
| 0x3f5dd => Some (3,
	Move (V_TEMP 0x33080) (Var R_EAX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x33080)) (Word 0x20 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x33080)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x20 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x33180) (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x20 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x33180)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f5e0: JC 0x0003f5cb *)
(*     259552: JC 0x0003f5cb *)
| 0x3f5e0 => Some (2,
	If (Cast CAST_LOW 1 (Var R_CF)) (
		Jmp (Word 0x3f5cb 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f5e2: MOVZX ECX,byte ptr [EBX] *)
(*     259554: MOVZX ECX,byte ptr [EBX] *)
| 0x3f5e2 => Some (3,
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var R_EBX) LittleE 1) $;
	Move R_ECX (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb800)))
)

(* 0x0003f5e5: XOR EAX,EAX *)
(*     259557: XOR EAX,EAX *)
| 0x3f5e5 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_EAX (BinOp OP_XOR (Var R_EAX) (Var R_EAX)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EAX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EAX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EAX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f5e7: TEST CL,CL *)
(*     259559: TEST CL,CL *)
| 0x3f5e7 => Some (2,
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

(* 0x0003f5e9: JZ 0x0003f62b *)
(*     259561: JZ 0x0003f62b *)
| 0x3f5e9 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x3f62b 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f5eb: CMP byte ptr [EBX + 0x1],0x0 *)
(*     259563: CMP byte ptr [EBX + 0x1],0x0 *)
| 0x3f5eb => Some (4,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EBX) (Word 0x1 32)) $;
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

(* 0x0003f5ef: JZ 0x0003f631 *)
(*     259567: JZ 0x0003f631 *)
| 0x3f5ef => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x3f631 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f5f1: LEA ESI,[ESI] *)
(*     259569: LEA ESI,[ESI] *)
| 0x3f5f1 => Some (7,
	Move R_ESI (Var R_ESI)
)

(* 0x0003f5f8: LEA ESI,[ESI] *)
(*     259576: LEA ESI,[ESI] *)
| 0x3f5f8 => Some (8,
	Move R_ESI (Var R_ESI)
)

(* 0x0003f600: MOVZX ECX,byte ptr [EBX] *)
(*     259584: MOVZX ECX,byte ptr [EBX] *)
| 0x3f600 => Some (3,
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var R_EBX) LittleE 1) $;
	Move R_ECX (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb800)))
)

(* 0x0003f603: TEST CL,CL *)
(*     259587: TEST CL,CL *)
| 0x3f603 => Some (2,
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

(* 0x0003f605: JZ 0x0003f662 *)
(*     259589: JZ 0x0003f662 *)
| 0x3f605 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x3f662 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f607: MOV EAX,ECX *)
(*     259591: MOV EAX,ECX *)
| 0x3f607 => Some (2,
	Move R_EAX (Var R_ECX)
)

(* 0x0003f609: MOV EDX,0x1 *)
(*     259593: MOV EDX,0x1 *)
| 0x3f609 => Some (5,
	Move R_EDX (Word 0x1 32)
)

(* 0x0003f60e: ADD EBX,0x1 *)
(*     259598: ADD EBX,0x1 *)
| 0x3f60e => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_EBX) (Word 0x1 32)) (Var R_EBX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_EBX) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EBX) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EBX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_EBX (BinOp OP_PLUS (Var R_EBX) (Word 0x1 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EBX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EBX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EBX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f611: SHR AL,0x5 *)
(*     259601: SHR AL,0x5 *)
| 0x3f611 => Some (3,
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

(* 0x0003f614: SHL EDX,CL *)
(*     259604: SHL EDX,CL *)
| 0x3f614 => Some (2,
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

(* 0x0003f616: MOVZX EAX,AL *)
(*     259606: MOVZX EAX,AL *)
| 0x3f616 => Some (3,
	Move R_EAX (Cast CAST_UNSIGNED 32 (Extract 7 0 (Var R_EAX)))
)

(* 0x0003f619: OR dword ptr [ESP + EAX*0x4],EDX *)
(*     259609: OR dword ptr [ESP + EAX*0x4],EDX *)
| 0x3f619 => Some (3,
	Move (V_TEMP 0x3500) (BinOp OP_TIMES (Var R_EAX) (Word 0x4 32)) $;
	Move (V_TEMP 0x3600) (BinOp OP_PLUS (Var R_ESP) (Var (V_TEMP 0x3500))) $;
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x5180) (Load (Var V_MEM32) (Var (V_TEMP 0x3600)) LittleE 4) $;
	Move (V_TEMP 0x5180) (BinOp OP_OR (Var (V_TEMP 0x5180)) (Var R_EDX)) $;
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

(* 0x0003f61c: JMP 0x0003f600 *)
(*     259612: JMP 0x0003f600 *)
| 0x3f61c => Some (2,
	Jmp (Word 0x3f600 32)
)

(* 0x0003f620: ADD EAX,0x1 *)
(*     259616: ADD EAX,0x1 *)
| 0x3f620 => Some (3,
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

(* 0x0003f623: CMP CL,byte ptr [EAX] *)
(*     259619: CMP CL,byte ptr [EAX] *)
| 0x3f623 => Some (2,
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var R_EAX) LittleE 1) $;
	Move (V_TEMP 0x33680) (Var (V_TEMP 0xb800)) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Extract 7 0 (Var R_ECX)) (Var (V_TEMP 0x33680)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_ECX)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_ECX)) (Var (V_TEMP 0x33680))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_ECX)) (Var (V_TEMP 0x33680))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x33680)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x33780) (BinOp OP_MINUS (Extract 7 0 (Var R_ECX)) (Var (V_TEMP 0x33680))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x33780)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x33780)) (Word 0x0 8))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x33780)) (Word 0xff 8)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f625: JZ 0x0003f620 *)
(*     259621: JZ 0x0003f620 *)
| 0x3f625 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x3f620 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f627: SUB EAX,dword ptr [ESP + 0x2c] *)
(*     259623: SUB EAX,dword ptr [ESP + 0x2c] *)
| 0x3f627 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x2c 32) (Var R_ESP)) $;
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

(* 0x0003f62b: ADD ESP,0x20 *)
(*     259627: ADD ESP,0x20 *)
| 0x3f62b => Some (3,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_ESP) (Word 0x20 32)) (Var R_ESP))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_ESP) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ESP) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x20 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ESP) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ESP) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ESP) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f62e: POP EBX *)
(*     259630: POP EBX *)
| 0x3f62e => Some (1,
	Move (V_TEMP 0x43980) (Word 0x0 32) $;
	Move (V_TEMP 0x43980) (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Move R_EBX (Var (V_TEMP 0x43980))
)

(* 0x0003f62f: POP ESI *)
(*     259631: POP ESI *)
| 0x3f62f => Some (1,
	Move (V_TEMP 0x43980) (Word 0x0 32) $;
	Move (V_TEMP 0x43980) (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Move R_ESI (Var (V_TEMP 0x43980))
)

(* 0x0003f630: RET *)
(*     259632: RET *)
| 0x3f630 => Some (1,
	Move R_EIP (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Jmp (Var R_EIP)
)

(* 0x0003f631: MOV EAX,dword ptr [ESP + 0x2c] *)
(*     259633: MOV EAX,dword ptr [ESP + 0x2c] *)
| 0x3f631 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x2c 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (Var (V_TEMP 0xb900))
)

(* 0x0003f635: JMP 0x0003f623 *)
(*     259637: JMP 0x0003f623 *)
| 0x3f635 => Some (2,
	Jmp (Word 0x3f623 32)
)

(* 0x0003f640: ADD EAX,0x1 *)
(*     259648: ADD EAX,0x1 *)
| 0x3f640 => Some (3,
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

(* 0x0003f643: MOVZX ECX,byte ptr [EAX] *)
(*     259651: MOVZX ECX,byte ptr [EAX] *)
| 0x3f643 => Some (3,
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var R_EAX) LittleE 1) $;
	Move R_ECX (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb800)))
)

(* 0x0003f646: TEST CL,CL *)
(*     259654: TEST CL,CL *)
| 0x3f646 => Some (2,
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

(* 0x0003f648: JZ 0x0003f627 *)
(*     259656: JZ 0x0003f627 *)
| 0x3f648 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x3f627 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f64a: MOV EDX,ECX *)
(*     259658: MOV EDX,ECX *)
| 0x3f64a => Some (2,
	Move R_EDX (Var R_ECX)
)

(* 0x0003f64c: SHR DL,0x5 *)
(*     259660: SHR DL,0x5 *)
| 0x3f64c => Some (3,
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

(* 0x0003f64f: MOVZX ESI,DL *)
(*     259663: MOVZX ESI,DL *)
| 0x3f64f => Some (3,
	Move R_ESI (Cast CAST_UNSIGNED 32 (Extract 7 0 (Var R_EDX)))
)

(* 0x0003f652: MOV EDX,0x1 *)
(*     259666: MOV EDX,0x1 *)
| 0x3f652 => Some (5,
	Move R_EDX (Word 0x1 32)
)

(* 0x0003f657: SHL EDX,CL *)
(*     259671: SHL EDX,CL *)
| 0x3f657 => Some (2,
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

(* 0x0003f659: MOV ECX,EDX *)
(*     259673: MOV ECX,EDX *)
| 0x3f659 => Some (2,
	Move R_ECX (Var R_EDX)
)

(* 0x0003f65b: AND ECX,dword ptr [ESP + ESI*0x4] *)
(*     259675: AND ECX,dword ptr [ESP + ESI*0x4] *)
| 0x3f65b => Some (3,
	Move (V_TEMP 0x3500) (BinOp OP_TIMES (Var R_ESI) (Word 0x4 32)) $;
	Move (V_TEMP 0x3600) (BinOp OP_PLUS (Var R_ESP) (Var (V_TEMP 0x3500))) $;
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3600)) LittleE 4) $;
	Move R_ECX (BinOp OP_AND (Var R_ECX) (Var (V_TEMP 0xb900))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ECX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ECX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ECX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0003f65e: JNZ 0x0003f640 *)
(*     259678: JNZ 0x0003f640 *)
| 0x3f65e => Some (2,
	Move (V_TEMP 0xbe00) (UnOp OP_NOT (Var R_ZF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xbe00))) (
		Jmp (Word 0x3f640 32)
	) (* else *) (
		Nop
	)
)

(* 0x0003f660: JMP 0x0003f627 *)
(*     259680: JMP 0x0003f627 *)
| 0x3f660 => Some (2,
	Jmp (Word 0x3f627 32)
)

(* 0x0003f662: MOV EAX,dword ptr [ESP + 0x2c] *)
(*     259682: MOV EAX,dword ptr [ESP + 0x2c] *)
| 0x3f662 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x2c 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (Var (V_TEMP 0xb900))
)

(* 0x0003f666: JMP 0x0003f643 *)
(*     259686: JMP 0x0003f643 *)
| 0x3f666 => Some (2,
	Jmp (Word 0x3f643 32)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x86typctx strspn_i386.
Proof. Picinae_typecheck. Qed.
