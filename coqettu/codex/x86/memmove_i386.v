(* Automatically generated with pcode2coq
arch: i386
file: ld-musl-i386.so.1
SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
function: memmove
*)

Require Import Picinae_i386.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition memmove_i386 : program := fun _ a => match a with

(* 0x00075de7: MOV EAX,dword ptr [ESP + 0x4] *)
(*     482791: MOV EAX,dword ptr [ESP + 0x4] *)
| 0x75de7 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x4 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (Var (V_TEMP 0xb900))
)

(* 0x00075deb: SUB EAX,dword ptr [ESP + 0x8] *)
(*     482795: SUB EAX,dword ptr [ESP + 0x8] *)
| 0x75deb => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x8 32) (Var R_ESP)) $;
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

(* 0x00075def: CMP EAX,dword ptr [ESP + 0xc] *)
(*     482799: CMP EAX,dword ptr [ESP + 0xc] *)
| 0x75def => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0xc 32) (Var R_ESP)) $;
	Move (V_TEMP 0x5180) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move (V_TEMP 0x33b00) (Var (V_TEMP 0x5180)) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var R_EAX) (Var (V_TEMP 0x33b00)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_EAX) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_EAX) (Var (V_TEMP 0x33b00))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_EAX) (Var (V_TEMP 0x33b00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x33b00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x33c00) (BinOp OP_MINUS (Var R_EAX) (Var (V_TEMP 0x33b00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x33c00)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x33c00)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x33c00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00075df3: JNC 0x00075dad *)
(*     482803: JNC 0x00075dad *)
| 0x75df3 => Some (6,
	Move (V_TEMP 0xbd00) (UnOp OP_NOT (Var R_CF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xbd00))) (
		Jmp (Word 0x75dad 32)
	) (* else *) (
		Nop
	)
)

(* 0x00075df9: PUSH ESI *)
(*     482809: PUSH ESI *)
| 0x75df9 => Some (1,
	Move (V_TEMP 0x20a80) (Var R_ESI) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x00075dfa: PUSH EDI *)
(*     482810: PUSH EDI *)
| 0x75dfa => Some (1,
	Move (V_TEMP 0x20a80) (Var R_EDI) $;
	Move R_ESP (BinOp OP_MINUS (Var R_ESP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ESP) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x20a80))) LittleE 4)
)

(* 0x00075dfb: MOV EDI,dword ptr [ESP + 0xc] *)
(*     482811: MOV EDI,dword ptr [ESP + 0xc] *)
| 0x75dfb => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0xc 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EDI (Var (V_TEMP 0xb900))
)

(* 0x00075dff: MOV ESI,dword ptr [ESP + 0x10] *)
(*     482815: MOV ESI,dword ptr [ESP + 0x10] *)
| 0x75dff => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x10 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_ESI (Var (V_TEMP 0xb900))
)

(* 0x00075e03: MOV ECX,dword ptr [ESP + 0x14] *)
(*     482819: MOV ECX,dword ptr [ESP + 0x14] *)
| 0x75e03 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x14 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_ECX (Var (V_TEMP 0xb900))
)

(* 0x00075e07: LEA EDI,[EDI + ECX*0x1 + -0x1] *)
(*     482823: LEA EDI,[EDI + ECX*0x1 + -0x1] *)
| 0x75e07 => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xffffffff 32) (Var R_EDI)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move R_EDI (Var (V_TEMP 0x3a00))
)

(* 0x00075e0b: LEA ESI,[ESI + ECX*0x1 + -0x1] *)
(*     482827: LEA ESI,[ESI + ECX*0x1 + -0x1] *)
| 0x75e0b => Some (4,
	Move (V_TEMP 0x3880) (BinOp OP_PLUS (Word 0xffffffff 32) (Var R_ESI)) $;
	Move (V_TEMP 0x3900) (BinOp OP_TIMES (Var R_ECX) (Word 0x1 32)) $;
	Move (V_TEMP 0x3a00) (BinOp OP_PLUS (Var (V_TEMP 0x3880)) (Var (V_TEMP 0x3900))) $;
	Move R_ESI (Var (V_TEMP 0x3a00))
)

(* 0x00075e0f: STD *)
(*     482831: STD *)
| 0x75e0f => Some (1,
	Move R_DF (Cast CAST_LOW 1 (Word 0x1 8))
)

(* 0x00075e10: MOVSB.REP ES:EDI,ESI *)
(*     482832: MOVSB.REP ES:EDI,ESI *)
| 0x75e10 => Some (2,
	Move (V_TEMP 0xc980) (BinOp OP_EQ (Var R_ECX) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xc980))) (
		Jmp (Word 0x75e12 32)
	) (* else *) (
		Nop
	) $;
	Move R_ECX (BinOp OP_MINUS (Var R_ECX) (Word 0x1 32)) $;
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
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa800)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xaa80))) LittleE 1) $;
	Jmp (Word 0x75e10 32)
)

(* 0x00075e12: CLD *)
(*     482834: CLD *)
| 0x75e12 => Some (1,
	Move R_DF (Cast CAST_LOW 1 (Word 0x0 8))
)

(* 0x00075e13: LEA EAX,[EDI + 0x1] *)
(*     482835: LEA EAX,[EDI + 0x1] *)
| 0x75e13 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EDI) (Word 0x1 32)) $;
	Move R_EAX (Var (V_TEMP 0x3300))
)

(* 0x00075e16: POP EDI *)
(*     482838: POP EDI *)
| 0x75e16 => Some (1,
	Move (V_TEMP 0x43980) (Word 0x0 32) $;
	Move (V_TEMP 0x43980) (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Move R_EDI (Var (V_TEMP 0x43980))
)

(* 0x00075e17: POP ESI *)
(*     482839: POP ESI *)
| 0x75e17 => Some (1,
	Move (V_TEMP 0x43980) (Word 0x0 32) $;
	Move (V_TEMP 0x43980) (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
	Move R_ESI (Var (V_TEMP 0x43980))
)

(* 0x00075e18: RET *)
(*     482840: RET *)
| 0x75e18 => Some (1,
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

Theorem welltyped: welltyped_prog x86typctx memmove_i386.
Proof. Picinae_typecheck. Qed.
