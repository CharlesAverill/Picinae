(* Automatically generated with pcode2coq
arch: armv7
file: ld-musl-armhf.so.1
SHA256: 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
function: strchr
*)

Require Import Picinae_armv7.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strchr_armv7 : program := fun _ a => match a with

(* 0x0005b6ec: push {lr} *)
(*     374508: push {lr} *)
| 0x5b6ec => Some (2,
	Move R_MULT_ADDR (Var R_SP) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_LR)) LittleE 4) $;
	Move R_SP (Var R_MULT_ADDR)
)

(* 0x0005b6ee: sub sp,#0xc *)
(*     374510: sub sp,#0xc *)
| 0x5b6ee => Some (2,
	Move (V_TEMP 0x97380) (Word 0xc 32) $;
	Move R_SP (BinOp OP_MINUS (Var R_SP) (Var (V_TEMP 0x97380)))
)

(* 0x0005b6f0: str r1,[sp,#0x4] *)
(*     374512: str r1,[sp,#0x4] *)
| 0x5b6f0 => Some (2,
	Move (V_TEMP 0xa2b00) (BinOp OP_PLUS (Var R_SP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa2b00)) (Cast CAST_UNSIGNED 32 (Var R_R1)) LittleE 4)
)

(* 0x0005b6f2: bl 0x0005b706 *)
(*     374514: bl 0x0005b706 *)
| 0x5b6f2 => Some (4,
	Move R_LR (BinOp OP_OR (Word 0x5b6f6 32) (Word 0x1 32)) $;
	Move R_T (Cast CAST_LOW 1 (Word 0x1 8)) $;
	Move R_T (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_T))) $;
	Nop (* Unmodeled Op: CALLOTHER *) $;
	Jmp (Word 0x5b706 32)
)

(* 0x0005b6f6: ldrb.w r1,[sp,#0x4] *)
(*     374518: ldrb.w r1,[sp,#0x4] *)
| 0x5b6f6 => Some (4,
	Move (V_TEMP 0xa1a80) (BinOp OP_PLUS (Var R_SP) (Word 0x4 32)) $;
	Move (V_TEMP 0xa8f00) (Load (Var V_MEM32) (Var (V_TEMP 0xa1a80)) LittleE 1) $;
	Move R_R1 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xa8f00)))
)

(* 0x0005b6fa: ldrb r3,[r0,#0x0] *)
(*     374522: ldrb r3,[r0,#0x0] *)
| 0x5b6fa => Some (2,
	Move (V_TEMP 0xa2880) (BinOp OP_PLUS (Var R_R0) (Word 0x0 32)) $;
	Move (V_TEMP 0xa7980) (Load (Var V_MEM32) (Var (V_TEMP 0xa2880)) LittleE 1) $;
	Move R_R3 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xa7980)))
)

(* 0x0005b6fc: cmp r3,r1 *)
(*     374524: cmp r3,r1 *)
| 0x5b6fc => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var R_R1) (Var R_R3))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R3) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R3) (Var R_R1)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R3) (Var R_R1)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa7000) (BinOp OP_MINUS (Var R_R3) (Var R_R1)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa7000)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa7000)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005b6fe: it ne *)
(*     374526: it ne *)
| 0x5b6fe => Some (2,
	Move (V_TEMP 0x95c00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005b700: mov.ne r0,#0x0 *)
(*     374528: mov.ne r0,#0x0 *)
| 0x5b700 => Some (2,
	Move (V_TEMP 0x380) (BinOp OP_EQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x380))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5b702 32)
	) (* else *) (
		Nop
	) $;
	Move R_R0 (Word 0x0 32) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R0) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R0) (Word 0x0 32)))
)

(* 0x0005b702: add sp,#0xc *)
(*     374530: add sp,#0xc *)
| 0x5b702 => Some (2,
	Move (V_TEMP 0x97380) (Word 0xc 32) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Var (V_TEMP 0x97380)))
)

(* 0x0005b704: pop {pc} *)
(*     374532: pop {pc} *)
| 0x5b704 => Some (2,
	Move R_MULT_ADDR (Var R_SP) $;
	Move R_PC (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_SP (Var R_MULT_ADDR) $;
	Move (V_TEMP 0x0) (BinOp OP_AND (Var R_PC) (Word 0x1 32)) $;
	Move R_T (Cast CAST_LOW 1 (BinOp OP_NEQ (Var (V_TEMP 0x0)) (Word 0x0 32))) $;
	Move R_T (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_T))) $;
	Nop (* Unmodeled Op: CALLOTHER *) $;
	Move R_PC (BinOp OP_AND (Var R_PC) (Word 0xfffffffe 32)) $;
	Jmp (Var R_PC)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm7typctx strchr_armv7.
Proof. Picinae_typecheck. Qed.
