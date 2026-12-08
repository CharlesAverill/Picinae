(* Automatically generated with pcode2coq
arch: i386
file: ld-musl-i386.so.1
SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
function: ldiv
*)

Require Import Picinae_i386.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition ldiv_i386 : program := fun _ a => match a with

(* 0x0007527a: MOV EAX,dword ptr [ESP + 0x8] *)
(*     479866: MOV EAX,dword ptr [ESP + 0x8] *)
| 0x7527a => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x8 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_EAX (Var (V_TEMP 0xb900))
)

(* 0x0007527e: MOV ECX,dword ptr [ESP + 0x4] *)
(*     479870: MOV ECX,dword ptr [ESP + 0x4] *)
| 0x7527e => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0x4 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move R_ECX (Var (V_TEMP 0xb900))
)

(* 0x00075282: CDQ *)
(*     479874: CDQ *)
| 0x75282 => Some (1,
	Move (V_TEMP 0x32300) (Cast CAST_SIGNED 64 (Var R_EAX)) $;
	Move R_EDX (Cast CAST_LOW 32 (BinOp OP_RSHIFT (Var (V_TEMP 0x32300)) (Word 32 64)))
)

(* 0x00075283: IDIV dword ptr [ESP + 0xc] *)
(*     479875: IDIV dword ptr [ESP + 0xc] *)
| 0x75283 => Some (4,
	Move (V_TEMP 0x3b00) (BinOp OP_PLUS (Word 0xc 32) (Var R_ESP)) $;
	Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3b00)) LittleE 4) $;
	Move (V_TEMP 0x3b680) (Cast CAST_SIGNED 64 (Var (V_TEMP 0xb900))) $;
	Move (V_TEMP 0x3b700) (Cast CAST_UNSIGNED 64 (Var R_EDX)) $;
	Move (V_TEMP 0x3b780) (BinOp OP_LSHIFT (Var (V_TEMP 0x3b700)) (Word 0x20 64)) $;
	Move (V_TEMP 0x3b800) (Cast CAST_UNSIGNED 64 (Var R_EAX)) $;
	Move (V_TEMP 0x3b900) (BinOp OP_OR (Var (V_TEMP 0x3b780)) (Var (V_TEMP 0x3b800))) $;
	Move (V_TEMP 0x3ba00) (BinOp OP_SDIVIDE (Var (V_TEMP 0x3b900)) (Var (V_TEMP 0x3b680))) $;
	Move R_EAX (Cast CAST_LOW 32 (BinOp OP_RSHIFT (Var (V_TEMP 0x3ba00)) (Word 0 64))) $;
	Move (V_TEMP 0x3bb80) (BinOp OP_SMOD (Var (V_TEMP 0x3b900)) (Var (V_TEMP 0x3b680))) $;
	Move R_EDX (Cast CAST_LOW 32 (BinOp OP_RSHIFT (Var (V_TEMP 0x3bb80)) (Word 0 64)))
)

(* 0x00075287: MOV dword ptr [ECX],EAX *)
(*     479879: MOV dword ptr [ECX],EAX *)
| 0x75287 => Some (2,
	Move (V_TEMP 0x5180) (Var R_EAX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_ECX) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x00075289: MOV EAX,ECX *)
(*     479881: MOV EAX,ECX *)
| 0x75289 => Some (2,
	Move R_EAX (Var R_ECX)
)

(* 0x0007528b: MOV dword ptr [ECX + 0x4],EDX *)
(*     479883: MOV dword ptr [ECX + 0x4],EDX *)
| 0x7528b => Some (3,
	Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_ECX) (Word 0x4 32)) $;
	Move (V_TEMP 0x5180) (Var R_EDX) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0x3300)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5180))) LittleE 4)
)

(* 0x0007528e: RET 0x4 *)
(*     479886: RET 0x4 *)
| 0x7528e => Some (3,
	Move R_EIP (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
	Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 0x4 32)) $;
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

Theorem welltyped: welltyped_prog x86typctx ldiv_i386.
Proof. Picinae_typecheck. Qed.
