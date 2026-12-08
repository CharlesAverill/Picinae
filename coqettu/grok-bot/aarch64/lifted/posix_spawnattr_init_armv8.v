(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: posix_spawnattr_init
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition posix_spawnattr_init_armv8 : program := fun _ a => match a with

(* 0x00149518: stp x29,x30,[sp, #-0x10]! *)
(*    1348888: stp x29,x30,[sp, #-0x10]! *)
| 0x149518 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xfffffffffffffff0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0014951c: mov x2,#0x150 *)
(*    1348892: mov x2,#0x150 *)
| 0x14951c => Some (4,
	Move R_X2 (Word 0x150 64)
)

(* 0x00149520: mov w1,#0x0 *)
(*    1348896: mov w1,#0x0 *)
| 0x149520 => Some (4,
	Move R_X1 (Word 0x0 64)
)

(* 0x00149524: mov x29,sp *)
(*    1348900: mov x29,sp *)
| 0x149524 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x00149528: bl 0x00118400 *)
(*    1348904: bl 0x00118400 *)
| 0x149528 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x149528 64) (Word 0x4 64)) $;
	Jmp (Word 0x118400 64)
)

(* 0x0014952c: mov w0,#0x0 *)
(*    1348908: mov w0,#0x0 *)
| 0x14952c => Some (4,
	Move R_X0 (Word 0x0 64)
)

(* 0x00149530: ldp x29,x30,[sp], #0x10 *)
(*    1348912: ldp x29,x30,[sp], #0x10 *)
| 0x149530 => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x00149534: ret *)
(*    1348916: ret *)
| 0x149534 => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx posix_spawnattr_init_armv8.
Proof. Picinae_typecheck. Qed.
