(* strstr -- invariants for strstr_proof.v (musl x86_64; see there for the semantics,
   specification, provenance and input/output specification).  Written by Claude Opus 5.5
   (claude-opus-5-5) and checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strstr_amd64 CoqEtTu.programs.strchr_amd64 CoqEtTu.programs.strchrnul_amd64
               CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.twoway_strstr_amd64
               CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_callback.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strchrnul_proof CoqEtTu.proofs.strchr_proof
               CoqEtTu.proofs.twoway_inv.
Open Scope N.

Definition strstr_code : program := updateall2 strstr_amd64 (updateall2 strchr_program twoway_code).

Definition ss_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x1349ae | 0x134b02 | 0x124645 => true
  | _ => false end | _ => false end.

(* the same window conditions as twoway_strstr's (tw_ok), also for short needles *)
Definition ss_ok (m:memory) (h n Lh Ln rsp:N) :=
  nilfree m h Lh /\ m Ⓑ[h ⊕ Lh] = 0 /\ nilfree m n Ln /\ m Ⓑ[n ⊕ Ln] = 0 /\
  Lh + (Ln .| 63) < 2^62 /\ Ln < 2^62 /\
  ~ overlap 64 h (Lh + 1 + (Ln .| 63)) (rsp ⊖ FR) FR /\ ~ overlap 64 n (Ln + 1) (rsp ⊖ FR) FR.

Definition ss_post (s0:store) (m:memory) (h n Lh Ln:N) (st:store) :=
  tw_result m h n Lh Ln (st R_RAX) /\ stack_frame m (st V_MEM64) (s0 R_RSP) FR /\
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

(* the frame after SUB RSP,0x18 and the saved needle pointer *)
Definition ssf (s0:store) (m:memory) (h n Lh Ln:N) (st:store) :=
  stack_frame m (st V_MEM64) (s0 R_RSP) FR /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = n /\
  st R_RSP = s0 R_RSP ⊖ 24 /\ callee_saved_eq s0 st /\ ss_ok m h n Lh Ln (s0 R_RSP).

Definition ss_invs (s0:store) (m:memory) (h n Lh Ln:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x1349a0 => Some (st V_MEM64 = m /\ st R_RDI = h /\ st R_RSI = n /\ st R_RSP = s0 R_RSP /\
                      callee_saved_eq s0 st /\ ss_ok m h n Lh Ln (s0 R_RSP))
  | 0x1349b8 => Some (0 < Ln /\ st V_MEM64 = m [Ⓠ s0 R_RSP ⊖ 16 := n] /\ st R_RDI = h /\
                      st R_RSI = scast 8 32 (m Ⓑ[n]) /\ ssf s0 m h n Lh Ln st)
  (* needles of 2, 3 and 4 bytes: a window of the last letters, cursor at h + c *)
  | 0x134a4d => Some (exists c, Ln = 2 /\ 1 <= c /\ c <= Lh /\ (forall q, q + 1 < c -> ~ occ_at m h n Ln q) /\
                      st R_RAX = h ⊕ c /\ st R_RSI = X m n 0 * 256 + X m n 1 /\
                      st R_RDX mod 2^16 = Y m h (c - 1) * 256 + Y m h c /\ ssf s0 m h n Lh Ln st)
  | 0x134aad => Some (exists c, Ln = 3 /\ 2 <= c /\ c <= Lh /\ (forall q, q + 2 < c -> ~ occ_at m h n Ln q) /\
                      st R_RAX = h ⊕ c /\ st R_RSI = X m n 0 * 2^24 + X m n 1 * 2^16 + X m n 2 * 2^8 /\
                      st R_RDX = Y m h (c - 2) * 2^24 + Y m h (c - 1) * 2^16 + Y m h c * 2^8 /\ ssf s0 m h n Lh Ln st)
  | 0x134aed => Some (exists c, Ln = 4 /\ 3 <= c /\ c <= Lh /\ (forall q, q + 3 < c -> ~ occ_at m h n Ln q) /\
                      st R_RAX = h ⊕ c /\ st R_RSI = X m n 0 * 2^24 + X m n 1 * 2^16 + X m n 2 * 2^8 + X m n 3 /\
                      st R_RDX = Y m h (c - 3) * 2^24 + Y m h (c - 2) * 2^16 + Y m h (c - 1) * 2^8 + Y m h c /\
                      ssf s0 m h n Lh Ln st)
  (* needles of 5+ bytes: about to tail-call twoway_strstr(h + k, n) *)
  | 0x134a15 => Some (exists k, k < Lh /\ 4 < Ln /\ Y m h k = X m n 0 /\ (forall q, q < k -> ~ occ_at m h n Ln q) /\
                      st R_RAX = h ⊕ k /\ st R_RDX = n /\ ssf s0 m h n Lh Ln st)
  | 0x1349ae | 0x134b02 | 0x124645 => Some (ss_post s0 m h n Lh Ln st)
  | _ => None
  end | _ => None end.
