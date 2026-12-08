(* Automatically generated with pcode2coq
arch: i386
file: ld-musl-i386.so.1
SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
function: cfgetispeed
*)

Require Import Picinae_i386.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition cfgetispeed_i386 : program := fun _ a => match a with

(* 0x00076c5a: MOV EAX,dword ptr [ESP + 0x4] *)
(*     486490: MOV EAX,dword ptr [ESP + 0x4] *)
| 0x76c5a => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x4 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (Var (V_TEMP 0xb900))
)

(* 0x00076c5e: MOVZX EAX,word ptr [EAX + 0xa] *)
(*     486494: MOVZX EAX,word ptr [EAX + 0xa] *)
| 0x76c5e => Some (4,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EAX) (Word 0xa 32)) $;
	Move (V_TEMP 0xb880) (Load (Var V_MEM32) (Var (V_TEMP 0x3300)) LittleE 2) $;
	Move R_EAX (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xb880)))
)

(* 0x00076c62: AND EAX,0x100f *)
(*     486498: AND EAX,0x100f *)
| 0x76c62 => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_EAX (BinOp OP_AND (Var R_EAX) (Word 0x100f 32)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_EAX) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_EAX) (Word 0x0 32))) $;
	Move (V_TEMP 0x24c00) (BinOp OP_AND (Var R_EAX) (Word 0xff 32)) $;
	Move (V_TEMP 0x24c80) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x24c00)))) $;
	Move (V_TEMP 0x24d00) (BinOp OP_AND (Var (V_TEMP 0x24c80)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x24d00)) (Word 0x0 8)))
)

(* 0x00076c67: RET *)
(*     486503: RET *)
| 0x76c67 => Some (1,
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

Theorem welltyped: welltyped_prog x86typctx cfgetispeed_i386.
Proof. Picinae_typecheck. Qed.
