(* Automatically generated with pcode2coq
arch: i386
file: ld-musl-i386.so.1
SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
function: memcpy
*)

Require Import Picinae_i386.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition memcpy_i386 : program := fun _ a => match a with

(* 0x00075dad: PUSH ESI *)
(*     482733: PUSH ESI *)
| 0x75dad => Some (1,
	Move (V_TEMP 0x20a80) (Var R_ESI) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x00075dae: PUSH EDI *)
(*     482734: PUSH EDI *)
| 0x75dae => Some (1,
	Move (V_TEMP 0x20a80) (Var R_EDI) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x00075daf: MOV EDI,dword ptr [ESP + 0xc] *)
(*     482735: MOV EDI,dword ptr [ESP + 0xc] *)
| 0x75daf => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0xc 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EDI (Var (V_TEMP 0xb900))
)

(* 0x00075db3: MOV ESI,dword ptr [ESP + 0x10] *)
(*     482739: MOV ESI,dword ptr [ESP + 0x10] *)
| 0x75db3 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x10 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_ESI (Var (V_TEMP 0xb900))
)

(* 0x00075db7: MOV ECX,dword ptr [ESP + 0x14] *)
(*     482743: MOV ECX,dword ptr [ESP + 0x14] *)
| 0x75db7 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x14 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_ECX (Var (V_TEMP 0xb900))
)

(* 0x00075dbb: MOV EAX,EDI *)
(*     482747: MOV EAX,EDI *)
| 0x75dbb => Some (2,
	Move R_EAX (Var R_EDI)
)

(* 0x00075dbd: CMP ECX,0x4 *)
(*     482749: CMP ECX,0x4 *)
| 0x75dbd => Some (3,
	Move (V_TEMP 0x33080) (Var R_ECX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x33080)) (Word 0x4 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x33080)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x4 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x4 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x33180) (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x4 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x33180)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075dc0: JC 0x00075dd4 *)
(*     482752: JC 0x00075dd4 *)
| 0x75dc0 => Some (2,
	If (Cast CAST_LOW 1 (Var R_CF)) (
		Jmp (Word 0x75dd4 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075dc2: TEST EDI,0x3 *)
(*     482754: TEST EDI,0x3 *)
| 0x75dc2 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x56f00) (BinOp OP_AND (Var R_EDI) (Word 0x3 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x56f00)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x56f00)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x56f00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075dc8: JZ 0x00075dd4 *)
(*     482760: JZ 0x00075dd4 *)
| 0x75dc8 => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x75dd4 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075dca: MOVSB ES:EDI,ESI *)
(*     482762: MOVSB ES:EDI,ESI *)
| 0x75dca => Some (1,
	Move (V_TEMP 0xa800) (Var R_EDI) $;
	Move (V_TEMP 0xa880) (BinOp OP_PLUS (Var R_EDI) (Word 0x1 32)) $;
	Move (V_TEMP 0xa900) (Cast CAST_UNSIGNED 32 (Var R_DF)) $;
	Move (V_TEMP 0xa980) (BinOp OP_TIMES (Word 0x2 32) (Var (V_TEMP 0xa900))) $;
	Move R_EDI (BinOp OP_MINUS (Var (V_TEMP 0xa880)) (Var (V_TEMP 0xa980))) $;
	Move (V_TEMP 0x9480) (Var R_ESI) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_ESI) (Word 0x1 32)) $;
	Move (V_TEMP 0x9580) (Cast CAST_UNSIGNED 32 (Var R_DF)) $;
	Move (V_TEMP 0x9600) (BinOp OP_TIMES (Word 0x2 32) (Var (V_TEMP 0x9580))) $;
	Move R_ESI (BinOp OP_MINUS (Var (V_TEMP 0x9500)) (Var (V_TEMP 0x9600))) $;
	Move (V_TEMP 0x9700) (Load (Var V_MEM32) (Var (V_TEMP 0x9480)) LittleE 1) $;
	Move (V_TEMP 0xaa80) (Var (V_TEMP 0x9700)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa800)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xaa80))) LittleE 1)
)

(* 0x00075dcb: DEC ECX *)
(*     482763: DEC ECX *)
| 0x75dcb => Some (1,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_ECX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ECX) (Word 0x1 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_ECX) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_ECX (BinOp OP_MINUS (Var R_ECX) (Word 0x1 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_ECX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_ECX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_ECX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075dcc: TEST EDI,0x3 *)
(*     482764: TEST EDI,0x3 *)
| 0x75dcc => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x56f00) (BinOp OP_AND (Var R_EDI) (Word 0x3 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x56f00)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x56f00)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x56f00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075dd2: JNZ 0x00075dca *)
(*     482770: JNZ 0x00075dca *)
| 0x75dd2 => Some (2,
	Move (V_TEMP 0xbe00) (UnOp OP_NOT (Var R_ZF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xbe00))) (
		Jmp (Word 0x75dca 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075dd4: MOV EDX,ECX *)
(*     482772: MOV EDX,ECX *)
| 0x75dd4 => Some (2,
	Move R_EDX (Var R_ECX)
)

(* 0x00075dd6: SHR ECX,0x2 *)
(*     482774: SHR ECX,0x2 *)
| 0x75dd6 => Some (3,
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

(* 0x00075dd9: MOVSD.REP ES:EDI,ESI *)
(*     482777: MOVSD.REP ES:EDI,ESI *)
| 0x75dd9 => Some (2,
	Move (V_TEMP 0xc980) (BinOp OP_EQ (Var R_ECX) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xc980))) (
		Jmp (Word 0x75ddb 32)
	) (* else *) (
		Nop
	) $;
	Move R_ECX (BinOp OP_MINUS (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0xb500) (Var R_EDI) $;
	Move (V_TEMP 0xb580) (BinOp OP_PLUS (Var R_EDI) (Word 0x4 32)) $;
	Move (V_TEMP 0xb600) (Cast CAST_UNSIGNED 32 (Var R_DF)) $;
	Move (V_TEMP 0xb680) (BinOp OP_TIMES (Word 0x8 32) (Var (V_TEMP 0xb600))) $;
	Move R_EDI (BinOp OP_MINUS (Var (V_TEMP 0xb580)) (Var (V_TEMP 0xb680))) $;
	Move (V_TEMP 0xa180) (Var R_ESI) $;
	Move (V_TEMP 0xa200) (BinOp OP_PLUS (Var R_ESI) (Word 0x4 32)) $;
	Move (V_TEMP 0xa280) (Cast CAST_UNSIGNED 32 (Var R_DF)) $;
	Move (V_TEMP 0xa300) (BinOp OP_TIMES (Word 0x8 32) (Var (V_TEMP 0xa280))) $;
	Move R_ESI (BinOp OP_MINUS (Var (V_TEMP 0xa200)) (Var (V_TEMP 0xa300))) $;
	Move (V_TEMP 0xa400) (Load (Var V_MEM32) (Var (V_TEMP 0xa180)) LittleE 4) $;
	Move (V_TEMP 0xb780) (Var (V_TEMP 0xa400)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xb500)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb780))) LittleE 4) $;
	Jmp (Word 0x75dd9 32)
)

(* 0x00075ddb: AND EDX,0x3 *)
(*     482779: AND EDX,0x3 *)
| 0x75ddb => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_EDX (BinOp OP_AND (Var R_EDX) (Word 0x3 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EDX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EDX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EDX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075dde: JZ 0x00075de4 *)
(*     482782: JZ 0x00075de4 *)
| 0x75dde => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x75de4 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075de0: MOVSB ES:EDI,ESI *)
(*     482784: MOVSB ES:EDI,ESI *)
| 0x75de0 => Some (1,
	Move (V_TEMP 0xa800) (Var R_EDI) $;
	Move (V_TEMP 0xa880) (BinOp OP_PLUS (Var R_EDI) (Word 0x1 32)) $;
	Move (V_TEMP 0xa900) (Cast CAST_UNSIGNED 32 (Var R_DF)) $;
	Move (V_TEMP 0xa980) (BinOp OP_TIMES (Word 0x2 32) (Var (V_TEMP 0xa900))) $;
	Move R_EDI (BinOp OP_MINUS (Var (V_TEMP 0xa880)) (Var (V_TEMP 0xa980))) $;
	Move (V_TEMP 0x9480) (Var R_ESI) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_ESI) (Word 0x1 32)) $;
	Move (V_TEMP 0x9580) (Cast CAST_UNSIGNED 32 (Var R_DF)) $;
	Move (V_TEMP 0x9600) (BinOp OP_TIMES (Word 0x2 32) (Var (V_TEMP 0x9580))) $;
	Move R_ESI (BinOp OP_MINUS (Var (V_TEMP 0x9500)) (Var (V_TEMP 0x9600))) $;
	Move (V_TEMP 0x9700) (Load (Var V_MEM32) (Var (V_TEMP 0x9480)) LittleE 1) $;
	Move (V_TEMP 0xaa80) (Var (V_TEMP 0x9700)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa800)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xaa80))) LittleE 1)
)

(* 0x00075de1: DEC EDX *)
(*     482785: DEC EDX *)
| 0x75de1 => Some (1,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EDX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_EDX) (Word 0x1 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_EDX) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_EDX (BinOp OP_MINUS (Var R_EDX) (Word 0x1 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EDX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EDX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EDX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075de2: JNZ 0x00075de0 *)
(*     482786: JNZ 0x00075de0 *)
| 0x75de2 => Some (2,
	Move (V_TEMP 0xbe00) (UnOp OP_NOT (Var R_ZF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xbe00))) (
		Jmp (Word 0x75de0 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075de4: POP EDI *)
(*     482788: POP EDI *)
| 0x75de4 => Some (1,
	Move (V_TEMP 0x43980) (Word 0x0 32) $;
	Move (V_TEMP 0x43980) (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Move R_EDI (Var (V_TEMP 0x43980))
)

(* 0x00075de5: POP ESI *)
(*     482789: POP ESI *)
| 0x75de5 => Some (1,
	Move (V_TEMP 0x43980) (Word 0x0 32) $;
	Move (V_TEMP 0x43980) (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Move R_ESI (Var (V_TEMP 0x43980))
)

(* 0x00075de6: RET *)
(*     482790: RET *)
| 0x75de6 => Some (1,
	Move R_EIP (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Jmp (Var R_EIP)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x86typctx memcpy_i386.
Proof. Picinae_typecheck. Qed.
