(* Automatically generated with pcode2coq
arch: i386
file: ld-musl-i386.so.1
SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
function: longjmp
*)

Require Import Picinae_i386.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition longjmp_i386 : program := fun _ a => match a with

(* 0x0006e814: MOV EDX,dword ptr [ESP + 0x4] *)
(*     452628: MOV EDX,dword ptr [ESP + 0x4] *)
| 0x6e814 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x4 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EDX (Var (V_TEMP 0xb900))
)

(* 0x0006e818: MOV EAX,dword ptr [ESP + 0x8] *)
(*     452632: MOV EAX,dword ptr [ESP + 0x8] *)
| 0x6e818 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x8 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (Var (V_TEMP 0xb900))
)

(* 0x0006e81c: CMP EAX,0x1 *)
(*     452636: CMP EAX,0x1 *)
| 0x6e81c => Some (3,
	Move (V_TEMP 0x33080) (Var R_EAX) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (Var (V_TEMP 0x33080)) (Word 0x1 32))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x33080)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x1 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x33180) (BinOp OP_MINUS (Var (V_TEMP 0x33080)) (Word 0x1 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x33180)) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var (V_TEMP 0x33180)) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0006e81f: ADC AL,0x0 *)
(*     452639: ADC AL,0x0 *)
| 0x6e81f => Some (2,
	Move (V_TEMP 0x24080) (Cast CAST_UNSIGNED 8 (Var R_CF)) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Extract 7 0 (Var R_EAX)) (Word 0x0 8)) (Extract 7 0 (Var R_EAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 7 0 (Var R_EAX)) (Word 0x0 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_EAX)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_EAX)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x24280) (BinOp OP_PLUS (Extract 7 0 (Var R_EAX)) (Word 0x0 8)) $;
	Move (V_TEMP 0x24300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var (V_TEMP 0x24280)) (Var (V_TEMP 0x24080))) (Var (V_TEMP 0x24280)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var R_CF) (Cast CAST_LOW 1 (Var (V_TEMP 0x24300)))))) $;
	Move (V_TEMP 0x24400) (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var (V_TEMP 0x24280)) (Var (V_TEMP 0x24080))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x24280)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x24280)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x24080)) (Word 7 8)) (Word 1 8))) (Word 1 8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_XOR (Var R_OF) (Cast CAST_LOW 1 (Var (V_TEMP 0x24400)))))) $;
	Move R_EAX (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 32 (BinOp OP_PLUS (Var (V_TEMP 0x24280)) (Var (V_TEMP 0x24080)))) (Word 0 32)) (BinOp OP_AND (Var R_EAX) (Word 0xFFFFFF00 32))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Extract 7 0 (Var R_EAX)) (Word 0x0 8))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Extract 7 0 (Var R_EAX)) (Word 0x0 8))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Extract 7 0 (Var R_EAX)) (Word 0xff 8)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x0006e821: MOV EBX,dword ptr [EDX] *)
(*     452641: MOV EBX,dword ptr [EDX] *)
| 0x6e821 => Some (2,
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var R_EDX) LittleE 4) $;
	Move R_EBX (Var (V_TEMP 0xb900))
)

(* 0x0006e823: MOV ESI,dword ptr [EDX + 0x4] *)
(*     452643: MOV ESI,dword ptr [EDX + 0x4] *)
| 0x6e823 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EDX) (Word 0x4 32)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3300)) LittleE 4) $;
	Move R_ESI (Var (V_TEMP 0xb900))
)

(* 0x0006e826: MOV EDI,dword ptr [EDX + 0x8] *)
(*     452646: MOV EDI,dword ptr [EDX + 0x8] *)
| 0x6e826 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EDX) (Word 0x8 32)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3300)) LittleE 4) $;
	Move R_EDI (Var (V_TEMP 0xb900))
)

(* 0x0006e829: MOV EBP,dword ptr [EDX + 0xc] *)
(*     452649: MOV EBP,dword ptr [EDX + 0xc] *)
| 0x6e829 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EDX) (Word 0xc 32)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3300)) LittleE 4) $;
	Move R_EBP (Var (V_TEMP 0xb900))
)

(* 0x0006e82c: MOV ESP,dword ptr [EDX + 0x10] *)
(*     452652: MOV ESP,dword ptr [EDX + 0x10] *)
| 0x6e82c => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EDX) (Word 0x10 32)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3300)) LittleE 4) $;
	Move R_ESP (Var (V_TEMP 0xb900))
)

(* 0x0006e82f: JMP dword ptr [EDX + 0x14] *)
(*     452655: JMP dword ptr [EDX + 0x14] *)
| 0x6e82f => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EDX) (Word 0x14 32)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3300)) LittleE 4) $;
	Jmp (Var (V_TEMP 0xb900))
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x86typctx longjmp_i386.
Proof. Picinae_typecheck. Qed.
