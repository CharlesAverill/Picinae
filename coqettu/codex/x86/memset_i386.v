(* Automatically generated with pcode2coq
arch: i386
file: ld-musl-i386.so.1
SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
function: memset
*)

Require Import Picinae_i386.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition memset_i386 : program := fun _ a => match a with

(* 0x00075e19: MOV ECX,dword ptr [ESP + 0xc] *)
(*     482841: MOV ECX,dword ptr [ESP + 0xc] *)
| 0x75e19 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0xc 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_ECX (Var (V_TEMP 0xb900))
)

(* 0x00075e1d: CMP ECX,0x3e *)
(*     482845: CMP ECX,0x3e *)
| 0x75e1d => Some (3,
	Move (V_TEMP 0x33080) (Var R_ECX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x33080)) (Word 0x3e 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x33080)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x3e 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x3e 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x3e 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x33180) (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x3e 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x33180)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075e20: JA 0x00075e90 *)
(*     482848: JA 0x00075e90 *)
| 0x75e20 => Some (2,
	Move (V_TEMP 0xbf80) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var R_CF) (Var R_ZF))) $;
	Move (V_TEMP 0xc080) (UnOp OP_NOT (Var (V_TEMP 0xbf80))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xc080))) (
		Jmp (Word 0x75e90 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075e22: MOV DL,byte ptr [ESP + 0x8] *)
(*     482850: MOV DL,byte ptr [ESP + 0x8] *)
| 0x75e22 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x8 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 1) $;
	Move R_EDX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb800))) (Word 0 32)) (BinOp OP_AND (Var R_EDX) (Word 0xFFFFFF00 32)))
)

(* 0x00075e26: MOV EAX,dword ptr [ESP + 0x4] *)
(*     482854: MOV EAX,dword ptr [ESP + 0x4] *)
| 0x75e26 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x4 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (Var (V_TEMP 0xb900))
)

(* 0x00075e2a: TEST ECX,ECX *)
(*     482858: TEST ECX,ECX *)
| 0x75e2a => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x57200) (BinOp OP_AND (Var R_ECX) (Var R_ECX)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x57200)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x57200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x57200)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075e2c: JZ 0x00075e8f *)
(*     482860: JZ 0x00075e8f *)
| 0x75e2c => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x75e8f 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075e2e: MOV DH,DL *)
(*     482862: MOV DH,DL *)
| 0x75e2e => Some (2,
	Move R_EDX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 32 (Extract 7 0 (Var R_EDX))) (Word 8 32)) (BinOp OP_AND (Var R_EDX) (Word 0xFFFF00FF 32)))
)

(* 0x00075e30: MOV byte ptr [EAX],DL *)
(*     482864: MOV byte ptr [EAX],DL *)
| 0x75e30 => Some (2,
	Move (V_TEMP 0x5080) (Extract 7 0 (Var R_EDX)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_EAX) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0x5080))) LittleE 1)
)

(* 0x00075e32: MOV byte ptr [EAX + ECX*0x1 + -0x1],DL *)
(*     482866: MOV byte ptr [EAX + ECX*0x1 + -0x1],DL *)
| 0x75e32 => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xffffffff 32) (Var R_EAX)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5080) (Extract 7 0 (Var R_EDX)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0x5080))) LittleE 1)
)

(* 0x00075e36: CMP ECX,0x2 *)
(*     482870: CMP ECX,0x2 *)
| 0x75e36 => Some (3,
	Move (V_TEMP 0x33080) (Var R_ECX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x33080)) (Word 0x2 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x33080)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x2 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x2 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x33180) (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x2 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x33180)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075e39: JBE 0x00075e8f *)
(*     482873: JBE 0x00075e8f *)
| 0x75e39 => Some (2,
	Move (V_TEMP 0xbf00) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var R_CF) (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xbf00))) (
		Jmp (Word 0x75e8f 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075e3b: MOV word ptr [EAX + 0x1],DX *)
(*     482875: MOV word ptr [EAX + 0x1],DX *)
| 0x75e3b => Some (4,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0x1 32)) $;
	Move (V_TEMP 0x5100) (Extract 15 0 (Var R_EDX)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x5100))) LittleE 2)
)

(* 0x00075e3f: MOV word ptr [EAX + ECX*0x1 + -0x3],DX *)
(*     482879: MOV word ptr [EAX + ECX*0x1 + -0x3],DX *)
| 0x75e3f => Some (5,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xfffffffd 32) (Var R_EAX)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5100) (Extract 15 0 (Var R_EDX)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x5100))) LittleE 2)
)

(* 0x00075e44: CMP ECX,0x6 *)
(*     482884: CMP ECX,0x6 *)
| 0x75e44 => Some (3,
	Move (V_TEMP 0x33080) (Var R_ECX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x33080)) (Word 0x6 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x33080)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x6 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x6 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x6 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x33180) (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x6 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x33180)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075e47: JBE 0x00075e8f *)
(*     482887: JBE 0x00075e8f *)
| 0x75e47 => Some (2,
	Move (V_TEMP 0xbf00) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var R_CF) (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xbf00))) (
		Jmp (Word 0x75e8f 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075e49: SHL EDX,0x10 *)
(*     482889: SHL EDX,0x10 *)
| 0x75e49 => Some (3,
	Move (V_TEMP 0x53080) (BinOp OP_AND (Word 0x10 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0x53100) (Var R_EDX) $;
	Move R_EDX (BinOp OP_LSHIFT (Var R_EDX) (Var (V_TEMP 0x53080))) $;
	Move (V_TEMP 0x27000) (BinOp OP_NEQ (Var (V_TEMP 0x53080)) (Word 0x0 32)) $;
	Move (V_TEMP 0x27080) (BinOp OP_MINUS (Var (V_TEMP 0x53080)) (Word 0x1 32)) $;
	Move (V_TEMP 0x27100) (BinOp OP_LSHIFT (Var (V_TEMP 0x53100)) (Var (V_TEMP 0x27080))) $;
	Move (V_TEMP 0x27200) (BinOp OP_SLT (Var (V_TEMP 0x27100)) (Word 0x0 32)) $;
	Move (V_TEMP 0x27280) (UnOp OP_NOT (Var (V_TEMP 0x27000))) $;
	Move (V_TEMP 0x27300) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27280)) (Var R_CF))) $;
	Move (V_TEMP 0x27380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27000)) (Var (V_TEMP 0x27200)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x27300))) (Cast CAST_LOW 1 (Var (V_TEMP 0x27380)))))) $;
	Move (V_TEMP 0x27500) (BinOp OP_EQ (Var (V_TEMP 0x53080)) (Word 0x1 32)) $;
	Move (V_TEMP 0x27580) (BinOp OP_SLT (Var R_EDX) (Word 0x0 32)) $;
	Move (V_TEMP 0x27680) (Cast CAST_UNSIGNED 8 (BinOp OP_XOR (Var R_CF) (Var (V_TEMP 0x27580)))) $;
	Move (V_TEMP 0x27700) (UnOp OP_NOT (Var (V_TEMP 0x27500))) $;
	Move (V_TEMP 0x27780) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27700)) (Var R_OF))) $;
	Move (V_TEMP 0x27800) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x27500)) (Cast CAST_LOW 1 (Var (V_TEMP 0x27680))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x27780))) (Cast CAST_LOW 1 (Var (V_TEMP 0x27800)))))) $;
	Move (V_TEMP 0x24e80) (BinOp OP_NEQ (Var (V_TEMP 0x53080)) (Word 0x0 32)) $;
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

(* 0x00075e4c: MOV DL,byte ptr [ESP + 0x8] *)
(*     482892: MOV DL,byte ptr [ESP + 0x8] *)
| 0x75e4c => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x8 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 1) $;
	Move R_EDX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb800))) (Word 0 32)) (BinOp OP_AND (Var R_EDX) (Word 0xFFFFFF00 32)))
)

(* 0x00075e50: MOV DH,byte ptr [ESP + 0x8] *)
(*     482896: MOV DH,byte ptr [ESP + 0x8] *)
| 0x75e50 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x8 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 1) $;
	Move R_EDX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb800))) (Word 8 32)) (BinOp OP_AND (Var R_EDX) (Word 0xFFFF00FF 32)))
)

(* 0x00075e54: MOV dword ptr [EAX + 0x3],EDX *)
(*     482900: MOV dword ptr [EAX + 0x3],EDX *)
| 0x75e54 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0x3 32)) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e57: MOV dword ptr [EAX + ECX*0x1 + -0x7],EDX *)
(*     482903: MOV dword ptr [EAX + ECX*0x1 + -0x7],EDX *)
| 0x75e57 => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xfffffff9 32) (Var R_EAX)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e5b: CMP ECX,0xe *)
(*     482907: CMP ECX,0xe *)
| 0x75e5b => Some (3,
	Move (V_TEMP 0x33080) (Var R_ECX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x33080)) (Word 0xe 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x33080)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0xe 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0xe 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xe 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x33180) (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0xe 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x33180)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075e5e: JBE 0x00075e8f *)
(*     482910: JBE 0x00075e8f *)
| 0x75e5e => Some (2,
	Move (V_TEMP 0xbf00) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var R_CF) (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xbf00))) (
		Jmp (Word 0x75e8f 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075e60: MOV dword ptr [EAX + 0x7],EDX *)
(*     482912: MOV dword ptr [EAX + 0x7],EDX *)
| 0x75e60 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0x7 32)) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e63: MOV dword ptr [EAX + 0xb],EDX *)
(*     482915: MOV dword ptr [EAX + 0xb],EDX *)
| 0x75e63 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0xb 32)) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e66: MOV dword ptr [EAX + ECX*0x1 + -0xf],EDX *)
(*     482918: MOV dword ptr [EAX + ECX*0x1 + -0xf],EDX *)
| 0x75e66 => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xfffffff1 32) (Var R_EAX)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e6a: MOV dword ptr [EAX + ECX*0x1 + -0xb],EDX *)
(*     482922: MOV dword ptr [EAX + ECX*0x1 + -0xb],EDX *)
| 0x75e6a => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xfffffff5 32) (Var R_EAX)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e6e: CMP ECX,0x1e *)
(*     482926: CMP ECX,0x1e *)
| 0x75e6e => Some (3,
	Move (V_TEMP 0x33080) (Var R_ECX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x33080)) (Word 0x1e 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x33080)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x1e 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x1e 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1e 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x33180) (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x1e 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x33180)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075e71: JBE 0x00075e8f *)
(*     482929: JBE 0x00075e8f *)
| 0x75e71 => Some (2,
	Move (V_TEMP 0xbf00) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var R_CF) (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xbf00))) (
		Jmp (Word 0x75e8f 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075e73: MOV dword ptr [EAX + 0xf],EDX *)
(*     482931: MOV dword ptr [EAX + 0xf],EDX *)
| 0x75e73 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0xf 32)) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e76: MOV dword ptr [EAX + 0x13],EDX *)
(*     482934: MOV dword ptr [EAX + 0x13],EDX *)
| 0x75e76 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0x13 32)) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e79: MOV dword ptr [EAX + 0x17],EDX *)
(*     482937: MOV dword ptr [EAX + 0x17],EDX *)
| 0x75e79 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0x17 32)) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e7c: MOV dword ptr [EAX + 0x1b],EDX *)
(*     482940: MOV dword ptr [EAX + 0x1b],EDX *)
| 0x75e7c => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0x1b 32)) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e7f: MOV dword ptr [EAX + ECX*0x1 + -0x1f],EDX *)
(*     482943: MOV dword ptr [EAX + ECX*0x1 + -0x1f],EDX *)
| 0x75e7f => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xffffffe1 32) (Var R_EAX)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e83: MOV dword ptr [EAX + ECX*0x1 + -0x1b],EDX *)
(*     482947: MOV dword ptr [EAX + ECX*0x1 + -0x1b],EDX *)
| 0x75e83 => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xffffffe5 32) (Var R_EAX)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e87: MOV dword ptr [EAX + ECX*0x1 + -0x17],EDX *)
(*     482951: MOV dword ptr [EAX + ECX*0x1 + -0x17],EDX *)
| 0x75e87 => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xffffffe9 32) (Var R_EAX)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e8b: MOV dword ptr [EAX + ECX*0x1 + -0x13],EDX *)
(*     482955: MOV dword ptr [EAX + ECX*0x1 + -0x13],EDX *)
| 0x75e8b => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xffffffed 32) (Var R_EAX)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e8f: RET *)
(*     482959: RET *)
| 0x75e8f => Some (1,
	Move R_EIP (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Jmp (Var R_EIP)
)

(* 0x00075e90: MOVZX EAX,byte ptr [ESP + 0x8] *)
(*     482960: MOVZX EAX,byte ptr [ESP + 0x8] *)
| 0x75e90 => Some (5,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x8 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb800) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 1) $;
	Move R_EAX (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb800)))
)

(* 0x00075e95: MOV dword ptr [ESP + 0xc],EDI *)
(*     482965: MOV dword ptr [ESP + 0xc],EDI *)
| 0x75e95 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0xc 32) (Var R_ESP)) $;
	Move (V_TEMP 0x5180) (Var R_EDI) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3b00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075e99: IMUL EAX,EAX,0x1010101 *)
(*     482969: IMUL EAX,EAX,0x1010101 *)
| 0x75e99 => Some (6,
	Move (V_TEMP 0x3d580) (Cast CAST_SIGNED 64 (Var R_EAX)) $;
	Move (V_TEMP 0x3d600) (Cast CAST_SIGNED 64 (Word 0x1010101 32)) $;
	Move (V_TEMP 0x3d700) (BinOp OP_TIMES (Var (V_TEMP 0x3d580)) (Var (V_TEMP 0x3d600))) $;
	Move R_EAX (Cast CAST_LOW 32 (BinOp OP_RSHIFT (Var (V_TEMP 0x3d700)) (Word 0 64))) $;
	Move (V_TEMP 0x3d880) (Cast CAST_LOW 32 (BinOp OP_RSHIFT (Var (V_TEMP 0x3d700)) (Word 32 64))) $;
	Move (V_TEMP 0x25b80) (Cast CAST_SIGNED 64 (Var R_EAX)) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_NEQ (Var (V_TEMP 0x25b80)) (Var (V_TEMP 0x3d700)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF)))
)

(* 0x00075e9f: MOV EDI,dword ptr [ESP + 0x4] *)
(*     482975: MOV EDI,dword ptr [ESP + 0x4] *)
| 0x75e9f => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x4 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EDI (Var (V_TEMP 0xb900))
)

(* 0x00075ea3: TEST EDI,0xf *)
(*     482979: TEST EDI,0xf *)
| 0x75ea3 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x56f00) (BinOp OP_AND (Var R_EDI) (Word 0xf 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x56f00)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x56f00)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x56f00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075ea9: MOV dword ptr [EDI + ECX*0x1 + -0x4],EAX *)
(*     482985: MOV dword ptr [EDI + ECX*0x1 + -0x4],EAX *)
| 0x75ea9 => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xfffffffc 32) (Var R_EDI)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move (V_TEMP 0x5180) (Var R_EAX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3a00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075ead: JNZ 0x00075ebd *)
(*     482989: JNZ 0x00075ebd *)
| 0x75ead => Some (2,
	Move (V_TEMP 0xbe00) (UnOp OP_NOT (Var R_ZF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xbe00))) (
		Jmp (Word 0x75ebd 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075eaf: SHR ECX,0x2 *)
(*     482991: SHR ECX,0x2 *)
| 0x75eaf => Some (3,
	Move (V_TEMP 0x55c80) (BinOp OP_AND (Word 0x2 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0x55d00) (Var R_ECX) $;
	Move R_ECX (BinOp OP_RSHIFT (Var R_ECX) (Var (V_TEMP 0x55c80))) $;
	Move (V_TEMP 0x28100) (BinOp OP_NEQ (Var (V_TEMP 0x55c80)) (Word 0x0 32)) $;
	Move (V_TEMP 0x28180) (BinOp OP_MINUS (Var (V_TEMP 0x55c80)) (Word 0x1 32)) $;
	Move (V_TEMP 0x28200) (BinOp OP_RSHIFT (Var (V_TEMP 0x55d00)) (Var (V_TEMP 0x28180))) $;
	Move (V_TEMP 0x28280) (BinOp OP_AND (Var (V_TEMP 0x28200)) (Word 0x1 32)) $;
	Move (V_TEMP 0x28380) (BinOp OP_NEQ (Var (V_TEMP 0x28280)) (Word 0x0 32)) $;
	Move (V_TEMP 0x28400) (UnOp OP_NOT (Var (V_TEMP 0x28100))) $;
	Move (V_TEMP 0x28480) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28400)) (Var R_CF))) $;
	Move (V_TEMP 0x28500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28100)) (Var (V_TEMP 0x28380)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x28480))) (Cast CAST_LOW 1 (Var (V_TEMP 0x28500)))))) $;
	Move (V_TEMP 0x28680) (BinOp OP_EQ (Var (V_TEMP 0x55c80)) (Word 0x1 32)) $;
	Move (V_TEMP 0x28780) (BinOp OP_SLT (Var (V_TEMP 0x55d00)) (Word 0x0 32)) $;
	Move (V_TEMP 0x28800) (UnOp OP_NOT (Var (V_TEMP 0x28680))) $;
	Move (V_TEMP 0x28880) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28800)) (Var R_OF))) $;
	Move (V_TEMP 0x28900) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x28680)) (Var (V_TEMP 0x28780)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x28880))) (Cast CAST_LOW 1 (Var (V_TEMP 0x28900)))))) $;
	Move (V_TEMP 0x24e80) (BinOp OP_NEQ (Var (V_TEMP 0x55c80)) (Word 0x0 32)) $;
	Move (V_TEMP 0x24f80) (BinOp OP_SLT (Var R_ECX) (Word 0x0 32)) $;
	Move (V_TEMP 0x25000) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25080) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25000)) (Var R_SF))) $;
	Move (V_TEMP 0x25100) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x24f80)))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25080))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25100)))))) $;
	Move (V_TEMP 0x25280) (BinOp OP_EQ (Var R_ECX) (Word 0x0 32)) $;
	Move (V_TEMP 0x25300) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25300)) (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x25280)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25380))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25400)))))) $;
	Move (V_TEMP 0x25500) (BinOp OP_AND (Var R_ECX) (Word 0xff 32)) $;
	Move (V_TEMP 0x25580) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x25500)))) $;
	Move (V_TEMP 0x25600) (BinOp OP_AND (Var (V_TEMP 0x25580)) (Word 0x1 8)) $;
	Move (V_TEMP 0x25700) (BinOp OP_EQ (Var (V_TEMP 0x25600)) (Word 0x0 8)) $;
	Move (V_TEMP 0x25780) (UnOp OP_NOT (Var (V_TEMP 0x24e80))) $;
	Move (V_TEMP 0x25800) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x25780)) (Var R_PF))) $;
	Move (V_TEMP 0x25880) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0x24e80)) (Var (V_TEMP 0x25700)))) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0x25800))) (Cast CAST_LOW 1 (Var (V_TEMP 0x25880))))))
)

(* 0x00075eb2: STOSD.REP ES:EDI *)
(*     482994: STOSD.REP ES:EDI *)
| 0x75eb2 => Some (2,
	Move (V_TEMP 0xc980) (BinOp OP_EQ (Var R_ECX) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xc980))) (
		Jmp (Word 0x75eb4 32)
	) (* else *) (
		Nop
	) $;
	Move R_ECX (BinOp OP_MINUS (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0xb500) (Var R_EDI) $;
	Move (V_TEMP 0xb580) (BinOp OP_PLUS (Var R_EDI) (Word 0x4 32)) $;
	Move (V_TEMP 0xb600) (Cast CAST_UNSIGNED 32 (Var R_DF)) $;
	Move (V_TEMP 0xb680) (BinOp OP_TIMES (Word 0x8 32) (Var (V_TEMP 0xb600))) $;
	Move R_EDI (BinOp OP_MINUS (Var (V_TEMP 0xb580)) (Var (V_TEMP 0xb680))) $;
	Move (V_TEMP 0xb780) (Var R_EAX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xb500)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb780))) LittleE 4) $;
	Jmp (Word 0x75eb2 32)
)

(* 0x00075eb4: MOV EAX,dword ptr [ESP + 0x4] *)
(*     482996: MOV EAX,dword ptr [ESP + 0x4] *)
| 0x75eb4 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x4 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (Var (V_TEMP 0xb900))
)

(* 0x00075eb8: MOV EDI,dword ptr [ESP + 0xc] *)
(*     483000: MOV EDI,dword ptr [ESP + 0xc] *)
| 0x75eb8 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0xc 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EDI (Var (V_TEMP 0xb900))
)

(* 0x00075ebc: RET *)
(*     483004: RET *)
| 0x75ebc => Some (1,
	Move R_EIP (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Jmp (Var R_EIP)
)

(* 0x00075ebd: XOR EDX,EDX *)
(*     483005: XOR EDX,EDX *)
| 0x75ebd => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_EDX (BinOp OP_XOR (Var R_EDX) (Var R_EDX)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EDX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EDX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EDX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075ebf: SUB EDX,EDI *)
(*     483007: SUB EDX,EDI *)
| 0x75ebf => Some (2,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_EDX) (Var R_EDI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EDX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_EDX) (Var R_EDI)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_EDX) (Var R_EDI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EDI) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_EDX (BinOp OP_MINUS (Var R_EDX) (Var R_EDI)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EDX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EDX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EDX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075ec1: AND EDX,0xf *)
(*     483009: AND EDX,0xf *)
| 0x75ec1 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_EDX (BinOp OP_AND (Var R_EDX) (Word 0xf 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EDX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EDX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EDX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075ec4: MOV dword ptr [EDI],EAX *)
(*     483012: MOV dword ptr [EDI],EAX *)
| 0x75ec4 => Some (2,
	Move (V_TEMP 0x5180) (Var R_EAX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_EDI) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075ec6: MOV dword ptr [EDI + 0x4],EAX *)
(*     483014: MOV dword ptr [EDI + 0x4],EAX *)
| 0x75ec6 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EDI) (Word 0x4 32)) $;
	Move (V_TEMP 0x5180) (Var R_EAX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075ec9: MOV dword ptr [EDI + 0x8],EAX *)
(*     483017: MOV dword ptr [EDI + 0x8],EAX *)
| 0x75ec9 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EDI) (Word 0x8 32)) $;
	Move (V_TEMP 0x5180) (Var R_EAX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075ecc: MOV dword ptr [EDI + 0xc],EAX *)
(*     483020: MOV dword ptr [EDI + 0xc],EAX *)
| 0x75ecc => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EDI) (Word 0xc 32)) $;
	Move (V_TEMP 0x5180) (Var R_EAX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075ecf: SUB ECX,EDX *)
(*     483023: SUB ECX,EDX *)
| 0x75ecf => Some (2,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_ECX) (Var R_EDX))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ECX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ECX) (Var R_EDX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ECX) (Var R_EDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EDX) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ECX (BinOp OP_MINUS (Var R_ECX) (Var R_EDX)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ECX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ECX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ECX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075ed1: ADD EDI,EDX *)
(*     483025: ADD EDI,EDX *)
| 0x75ed1 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_EDI) (Var R_EDX)) (Var R_EDI))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_EDI) (Var R_EDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EDI) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EDI) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EDX) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_EDI (BinOp OP_PLUS (Var R_EDI) (Var R_EDX)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EDI) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EDI) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EDI) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075ed3: JMP 0x00075eaf *)
(*     483027: JMP 0x00075eaf *)
| 0x75ed3 => Some (2,
	Jmp (Word 0x75eaf 32)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x86typctx memset_i386.
Proof. Picinae_typecheck. Qed.
