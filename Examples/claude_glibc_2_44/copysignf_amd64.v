(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: copysignf
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition copysignf_amd64 : program := fun _ a => match a with

(* 0x00145310: ENDBR64 *)
(*    1331984: ENDBR64 *)
| 0x145310 => Some (4,
	Nop
)

(* 0x00145314: ANDPS XMM0,xmmword ptr [0x002eac40] *)
(*    1331988: ANDPS XMM0,xmmword ptr [0x002eac40] *)
| 0x145314 => Some (7,
	Move (V_TEMP 0xff900) (Load (Var V_MEM64) (Word 0x2eac40 64) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (BinOp OP_AND (Extract 31 0 (Var R_YMM0)) (Extract 31 0 (Var (V_TEMP 0xff900))))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_AND (Extract 63 32 (Var R_YMM0)) (Extract 63 32 (Var (V_TEMP 0xff900)))) (Extract 31 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_AND (Extract 95 64 (Var R_YMM0)) (Extract 95 64 (Var (V_TEMP 0xff900)))) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_AND (Extract 127 96 (Var R_YMM0)) (Extract 127 96 (Var (V_TEMP 0xff900)))) (Extract 95 0 (Var R_YMM0))))
)

(* 0x0014531b: ANDPS XMM1,xmmword ptr [0x002eac50] *)
(*    1331995: ANDPS XMM1,xmmword ptr [0x002eac50] *)
| 0x14531b => Some (7,
	Move (V_TEMP 0xff900) (Load (Var V_MEM64) (Word 0x2eac50 64) LittleE 16) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (BinOp OP_AND (Extract 31 0 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0xff900))))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (BinOp OP_AND (Extract 63 32 (Var R_YMM1)) (Extract 63 32 (Var (V_TEMP 0xff900)))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (BinOp OP_AND (Extract 95 64 (Var R_YMM1)) (Extract 95 64 (Var (V_TEMP 0xff900)))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (BinOp OP_AND (Extract 127 96 (Var R_YMM1)) (Extract 127 96 (Var (V_TEMP 0xff900)))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x00145322: ORPS XMM0,XMM1 *)
(*    1332002: ORPS XMM0,XMM1 *)
| 0x145322 => Some (3,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (BinOp OP_OR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM1))))
)

(* 0x00145325: RET *)
(*    1332005: RET *)
| 0x145325 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx copysignf_amd64.
Proof. Picinae_typecheck. Qed.
