(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: localeconv
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition localeconv_amd64 : program := fun _ a => match a with

(* 0x00145b01: LEA RAX,[0x1a3b20] *)
(*    1334017: LEA RAX,[0x1a3b20] *)
| 0x145b01 => Some (7,
	Move R_RAX (Word 0x1a3b20 64)
)

(* 0x00145b08: RET *)
(*    1334024: RET *)
| 0x145b08 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx localeconv_amd64.
Proof. Picinae_typecheck. Qed.
