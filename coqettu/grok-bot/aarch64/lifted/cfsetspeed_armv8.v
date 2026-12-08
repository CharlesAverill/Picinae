(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: cfsetspeed
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition cfsetspeed_armv8 : program := fun _ a => match a with

(* 0x00160690: stp x29,x30,[sp, #-0x30]! *)
(*    1443472: stp x29,x30,[sp, #-0x30]! *)
| 0x160690 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xffffffffffffffd0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00160694: mov x29,sp *)
(*    1443476: mov x29,sp *)
| 0x160694 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x00160698: str x19,[sp, #0x10] *)
(*    1443480: str x19,[sp, #0x10] *)
| 0x160698 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X19)) LittleE 8)
)

(* 0x0016069c: mov x19,x0 *)
(*    1443484: mov x19,x0 *)
| 0x16069c => Some (4,
	Move R_X19 (Var R_X0)
)

(* 0x001606a0: bl 0x00160604 *)
(*    1443488: bl 0x00160604 *)
| 0x1606a0 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x1606a0 64) (Word 0x4 64)) $;
	Jmp (Word 0x160604 64)
)

(* 0x001606a4: mov w2,w0 *)
(*    1443492: mov w2,w0 *)
| 0x1606a4 => Some (4,
	Move R_X2 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_X0)))
)

(* 0x001606a8: cbz w0,0x001606bc *)
(*    1443496: cbz w0,0x001606bc *)
| 0x1606a8 => Some (4,
	Move (V_TEMP 0x18a80) (BinOp OP_EQ (Extract 31 0 (Var R_X0)) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18a80))) (
		Jmp (Word 0x1606bc 64)
	) (* else *) (
		Nop
	)
)

(* 0x001606ac: ldr x19,[sp, #0x10] *)
(*    1443500: ldr x19,[sp, #0x10] *)
| 0x1606ac => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move R_X19 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x001606b0: mov w0,w2 *)
(*    1443504: mov w0,w2 *)
| 0x1606b0 => Some (4,
	Move R_X0 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_X2)))
)

(* 0x001606b4: ldp x29,x30,[sp], #0x30 *)
(*    1443508: ldp x29,x30,[sp], #0x30 *)
| 0x1606b4 => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x30 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x001606b8: ret *)
(*    1443512: ret *)
| 0x1606b8 => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

(* 0x001606bc: mov x0,x19 *)
(*    1443516: mov x0,x19 *)
| 0x1606bc => Some (4,
	Move R_X0 (Var R_X19)
)

(* 0x001606c0: mov w1,#0x0 *)
(*    1443520: mov w1,#0x0 *)
| 0x1606c0 => Some (4,
	Move R_X1 (Word 0x0 64)
)

(* 0x001606c4: str w2,[sp, #0x2c] *)
(*    1443524: str w2,[sp, #0x2c] *)
| 0x1606c4 => Some (4,
	Move (V_TEMP 0x6000) (BinOp OP_PLUS (Var R_SP) (Word 0x2c 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6000)) (Cast CAST_UNSIGNED 32 (Extract 31 0 (Var R_X2))) LittleE 4)
)

(* 0x001606c8: bl 0x00160648 *)
(*    1443528: bl 0x00160648 *)
| 0x1606c8 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x1606c8 64) (Word 0x4 64)) $;
	Jmp (Word 0x160648 64)
)

(* 0x001606cc: ldr w2,[sp, #0x2c] *)
(*    1443532: ldr w2,[sp, #0x2c] *)
| 0x1606cc => Some (4,
	Move (V_TEMP 0x6000) (BinOp OP_PLUS (Var R_SP) (Word 0x2c 64)) $;
	Move (V_TEMP 0x24700) (Load (Var V_MEM64) (Var (V_TEMP 0x6000)) LittleE 4) $;
	Move R_X2 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x24700)))
)

(* 0x001606d0: b 0x001606ac *)
(*    1443536: b 0x001606ac *)
| 0x1606d0 => Some (4,
	Jmp (Word 0x1606ac 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx cfsetspeed_armv8.
Proof. Picinae_typecheck. Qed.
