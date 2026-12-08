(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: ldiv
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition ldiv_amd64 : program := fun _ a => match a with

(* 0x0014a240: ENDBR64 *)
(*    1352256: ENDBR64 *)
| 0x14a240 => Some (4,
	Nop
)

(* 0x0014a244: MOV RAX,RDI *)
(*    1352260: MOV RAX,RDI *)
| 0x14a244 => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0x0014a247: CQO *)
(*    1352263: CQO *)
| 0x14a247 => Some (2,
	Move (V_TEMP 0x7af00) (Cast CAST_SIGNED 128 (Var R_RAX)) $;
	Move R_RDX (Extract 127 64 (Var (V_TEMP 0x7af00)))
)

(* 0x0014a249: IDIV RSI *)
(*    1352265: IDIV RSI *)
| 0x14a249 => Some (3,
	Move (V_TEMP 0x93900) (Cast CAST_SIGNED 128 (Var R_RSI)) $;
	Move (V_TEMP 0x93a00) (Cast CAST_UNSIGNED 128 (Var R_RDX)) $;
	Move (V_TEMP 0x93b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x93a00)) (Word 64 128)) $;
	Move (V_TEMP 0x93c00) (Cast CAST_UNSIGNED 128 (Var R_RAX)) $;
	Move (V_TEMP 0x93e00) (BinOp OP_OR (Var (V_TEMP 0x93b00)) (Var (V_TEMP 0x93c00))) $;
	Move (V_TEMP 0x94000) (BinOp OP_SDIVIDE (Var (V_TEMP 0x93e00)) (Var (V_TEMP 0x93900))) $;
	Move R_RAX (Extract 63 0 (Var (V_TEMP 0x94000))) $;
	Move (V_TEMP 0x94300) (BinOp OP_SMOD (Var (V_TEMP 0x93e00)) (Var (V_TEMP 0x93900))) $;
	Move R_RDX (Extract 63 0 (Var (V_TEMP 0x94300)))
)

(* 0x0014a24c: RET *)
(*    1352268: RET *)
| 0x14a24c => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx ldiv_amd64.
Proof. Picinae_typecheck. Qed.
