(* Automatically generated with pcode2coq
arch: i386
file: ld-musl-i386.so.1
SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
function: setjmp
*)

Require Import Picinae_i386.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition setjmp_i386 : program := fun _ a => match a with

(* 0x0006e832: MOV EAX,dword ptr [ESP + 0x4] *)
(*     452658: MOV EAX,dword ptr [ESP + 0x4] *)
| 0x6e832 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x4 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (Var (V_TEMP 0xb900))
)

(* 0x0006e836: MOV dword ptr [EAX],EBX *)
(*     452662: MOV dword ptr [EAX],EBX *)
| 0x6e836 => Some (2,
	Move (V_TEMP 0x5180) (Var R_EBX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_EAX) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x0006e838: MOV dword ptr [EAX + 0x4],ESI *)
(*     452664: MOV dword ptr [EAX + 0x4],ESI *)
| 0x6e838 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0x4 32)) $;
	Move (V_TEMP 0x5180) (Var R_ESI) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x0006e83b: MOV dword ptr [EAX + 0x8],EDI *)
(*     452667: MOV dword ptr [EAX + 0x8],EDI *)
| 0x6e83b => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0x8 32)) $;
	Move (V_TEMP 0x5180) (Var R_EDI) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x0006e83e: MOV dword ptr [EAX + 0xc],EBP *)
(*     452670: MOV dword ptr [EAX + 0xc],EBP *)
| 0x6e83e => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0xc 32)) $;
	Move (V_TEMP 0x5180) (Var R_EBP) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x0006e841: LEA ECX,[ESP + 0x4] *)
(*     452673: LEA ECX,[ESP + 0x4] *)
| 0x6e841 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x4 32) (Var R_ESP)) $;
	Move R_ECX (Var (V_TEMP 0x3b00))
)

(* 0x0006e845: MOV dword ptr [EAX + 0x10],ECX *)
(*     452677: MOV dword ptr [EAX + 0x10],ECX *)
| 0x6e845 => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0x10 32)) $;
	Move (V_TEMP 0x5180) (Var R_ECX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x0006e848: MOV ECX,dword ptr [ESP] *)
(*     452680: MOV ECX,dword ptr [ESP] *)
| 0x6e848 => Some (3,
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ECX (Var (V_TEMP 0xb900))
)

(* 0x0006e84b: MOV dword ptr [EAX + 0x14],ECX *)
(*     452683: MOV dword ptr [EAX + 0x14],ECX *)
| 0x6e84b => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0x14 32)) $;
	Move (V_TEMP 0x5180) (Var R_ECX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x0006e84e: XOR EAX,EAX *)
(*     452686: XOR EAX,EAX *)
| 0x6e84e => Some (2,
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

(* 0x0006e850: RET *)
(*     452688: RET *)
| 0x6e850 => Some (1,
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

Theorem welltyped: welltyped_prog x86typctx setjmp_i386.
Proof. Picinae_typecheck. Qed.
