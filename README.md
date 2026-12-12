# Artifact: Scalable Machine-Checked Verification of Source-Free Native Code

This repository contains Picinæ and every specification and proof of the paper's
evaluation. Each claim of the form "function *f* of binary *B* satisfies
specification *S*" is a Rocq theorem in this repository. Checking the artifact means
having Rocq re-check those theorems, and comparing the specifications with the
documentation they formalize.

The LLMs, the Ghidra lifting step and the agent sessions are *not* needed to check
the results. The proofs are ordinary Rocq files, and the lifted programs are
committed. Section 6 explains how to regenerate the lifts.

## 1. Requirements

* Rocq 9.1.0 with `rocq-stdlib` 9.0.0 (opam packages `rocq-core.9.1.0`,
  `rocq-stdlib.9.0.0`), or Docker (Section 2).
* GNU make, Python 3.
* Memory: most files need under 2 GB, but some need up to 8 GB, and the largest glibc 2.44
  proofs need up to 13 GB (see `Examples/claude_glibc_2_44/build.sh`). Run `-j N` only
  if N × 8 GB fits in RAM.
* Time: about half an hour for the kick-the-tires check (Section 3). The full check
  (Section 4) takes several hours with `-j 2`. A single file, glibc's AVX2 `strcmp`,
  takes about an hour by itself.

## 2. Setup

Natively, from the repository root:

```sh
opam install rocq-core.9.1.0 rocq-stdlib.9.0.0
make            # builds Picinae (about a minute) and links it into artifact/picinae-core
```

With Docker, from the repository root:

```sh
docker build -t picinae-artifact -f artifact/Dockerfile .
docker run --rm -it --memory=24g --memory-swap=24g picinae-artifact
# inside the container: make && artifact/build_all.sh -j 2
```

Always give the container (or the process) a memory limit. A proof that exhausts
memory is then stopped instead of making the machine swap. On Linux without Docker:

```sh
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 artifact/build_all.sh -j 2
```

## 3. Kick the tires (about 30 minutes)

```sh
make
artifact/build_all.sh -j 2 core glibc235
python3 artifact/count.py
```

The glibc 2.35 rows should read **ARMv8: 23 functions, 126 instructions, 126 Qed,
2,203 lines** and **x64: 63 functions**, with every function in the *Checked*
column (paper Section 5.1).

The paper's running example (Section 3, Figures 1, 2 and 6) is
`coqettu/claude/x86_64/proofs/strcmp_proof.v`. Its lifted program is
`coqettu/claude/x86_64/programs/strcmp_amd64.v`. To check that one file:

```sh
artifact/build_all.sh musl-claude      # or, faster, only strcmp's dependencies:
make -C coqettu/claude/x86_64 Makefile.coq && \
  make -C coqettu/claude/x86_64 -f Makefile.coq proofs/strcmp_proof.vo
```

## 4. Full check

```sh
make
artifact/build_all.sh -j 2           # all campaigns; logs in artifact/logs/
python3 artifact/count.py            # per-campaign counts (paper Tables 1-3)
python3 artifact/count.py --list     # every counted function, with its size
```

`build_all.sh` runs `make -k` per campaign and writes one log per campaign. After a
complete run, the *Checked* column equals the *Funcs* column in every row: Rocq
has accepted the theorem of every counted function.

| Campaign (paper) | Directory | ISA | Agent |
|---|---|---|---|
| glibc 2.35 (§5.1) | `Examples/claude` | x64, ARMv8 | Claude |
| glibc 2.44 port (§5.6) | `Examples/claude_glibc_2_44` | x64 | Claude |
| musl 1.2.6 (§5.1, Tables 1–3) | `coqettu/claude/x86_64` | x64 | Claude |
| | `coqettu/codex/x86` | x86 | GPT-6.1-Sol |
| | `coqettu/kimi/armv7` | ARMv7 | K3.1 |
| | `coqettu/grok-bot/aarch64` | ARMv8 | Grok-bot |
| Linux 6.18.67 (§5.1) | `Examples/lin_kernel/x86_64` | x64 | Claude |

### How counts are computed

The functions the paper counts are listed in `artifact/included_functions.csv`
(campaign, ISA, agent, lifted program). These are the verified functions whose
specifications were reviewed against their documentation (Section 5.5).
`artifact/count.py` checks each of them and computes the statistics of Section 5:

* A **lifted program** is a `Definition f : program := …` in a lifter-generated file.
  Its **instructions** are its address cases. It **has a loop** if it branches
  backward within its own code.
* A listed program is **verified** if a `Theorem`/`Lemma` whose statement involves
  `satisfies_all` and the program is closed with `Qed`, and neither its file nor any
  file it imports contains `Admitted` or `admit`.
* It is **checked** if Rocq produced an up-to-date `.vo` for that theorem's file and
  everything it imports.
* **Qed** and **proof lines** count the agent-written (non-lifted) files behind the
  counted functions: the files of their theorems and every campaign file those
  import, each file once.

## 5. Claims and where to find them

| Paper | Evidence |
|---|---|
| §4.1 PIL syntax and semantics (Figs. 4, 5), "326 lines" | `Picinae_core.v` (329 non-blank, non-comment lines) |
| §4.1 ISA models | `Picinae_{i386,amd64,armv6m,armv7,armv8,riscv,s390x,sh2,cheriot,oki66k}.v` |
| §4.2 traces, invariant sets, `prove_invs` | `Picinae_theory.v` (`satisfies_all`, `prove_invs`) |
| §4.3 Ghidra lifter (p-code → PIL) | `tools/ghidra-lifter/` (`pcode2coq*.py`) |
| §4.3 Gallina lifters (RISC-V, ARMv7, ARMv6-M) | `Picinae_riscv.v`, `Picinae_armv7.v`, `Picinae_armv6m.v` |
| §4.3 verified type checker `typchk_stmt` | `Picinae_statics.v` |
| §4.3 memory-type checker `mtypchk_stmt`, `Picinae_mtypecheck` | `Picinae_mstatics.v`, ISA files |
| §4.4 symbolic interpreter, `psimpl` | `Picinae_finterp.v`, `Picinae_simplifier_v1_1.v` |
| §4.5 `elimstore`, `asimpl`/`bsimpl`/`csimpl`, `specsimpl`, `bitify`/`algify`, `lia_or_smt`, `solve_bits_inj` | `Picinae_auto.v` |
| §4.6 memory model, `getmem_noverlap` | `Picinae_core.v`, `Picinae_theory.v` |
| §4.6 `memsolve` | `Picinae_memsolve.v` |
| §4.7 `satisfies_all_pmono` (program subsets) | `Picinae_theory.v` |
| §4.9 `bigsteps`, `interactive_invs`, skill files | `tools/bigsteps`, `Picinae_core.v`, `skills/` |
| §4.9 / Fig. 6 proof header format | `coqettu/proof_header_template.v`, any `*_proof.v` |
| §5.1–5.2 campaigns and counts (Tables 1–3) | Section 4 above, `artifact/count.py` |
| §5.3 `sigisemptyset` counterexample (glibc 2.35) | `Examples/claude/amd64_sigisemptyset_proof.v` (`sigisemptyset_ignores_rt_signals`) |
| §5.3 `a64l` zero-extends | `Examples/claude/amd64_a64l_proof.v` (`a64l_no_sign_extension`) |
| §5.3 composition, `setjmp_returns_twice` | `coqettu/claude/x86_64/proofs/setjmp_longjmp_proof.v` |
| §5.3 agent-developed validation | `coqettu/codex/check_assumptions.py`, `coqettu/grok-bot/aarch64/proofs/Assumptions.v` |
| §5.6 proof repair, Table 4 | `Examples/claude_glibc_2_44/` (each proof's REPAIR NOTES), `docs/repairs_readme.md`, `docs/postconditions_diff_analysis.md` |
| Agent working notes | `coqettu/*/ROADMAP.md`, `Examples/claude/README.md`, `Examples/claude_glibc_2_44/BUILD.md` |

## 6. Binaries and lifting (optional)

Every lifted program names the binary it came from and its SHA-256, and every proof
header repeats it. `python3 artifact/check_binaries.py` lists the cited binaries.
`python3 artifact/check_binaries.py PATH…` checks local copies against them, e.g.
`python3 artifact/check_binaries.py coqettu/alpine_musl` for the included musl
binaries, or `cd coqettu/alpine_musl && sha256sum -c --ignore-missing ../sha256sums`.

| Binary | Source |
|---|---|
| glibc 2.35 x64 `libc.so.6` (`9b846df0…`) | Ubuntu 22.04 `libc6 2.35-0ubuntu3.12` (amd64) |
| glibc 2.35 ARMv8 `libc.so.6` (`79fd4eca…`) | Ubuntu 22.04 `libc6 2.35-0ubuntu3.15` (arm64) |
| glibc 2.44 x64 `libc.so.6` (`4f94bc93…`) | Ubuntu 26.10 `libc6 2.44-1ubuntu2` (amd64) |
| musl 1.2.6 (`coqettu/sha256sums`) | Alpine `musl-1.2.6-r6` for x86_64, x86, armv7, aarch64; included in `coqettu/alpine_musl/` (no longer on Alpine's mirrors) |
| Linux `vmlinux` (`2a27feaf…`) | `Examples/lin_kernel/x86_64/build/build_kernel.sh` |

Regenerating a lift needs Ghidra 12 with the patched SLEIGH modules; see
`skills/lifting/`, `tools/ghidra-lifter/README.md`,
`Examples/claude_glibc_2_44/lifter/` (including the SLEIGH patch
`lifter/sleigh/ghidra-12.1-x86-picinae.patch`) and
`Examples/lin_kernel/x86_64/README.md`. The
regenerated file should be identical to the committed one.

## 7. Notes on this artifact branch

This branch is `llm_generated_proofs` plus the following changes. No proof script
written by an agent was changed.

* **Merged** `ixb/memtypes2` (memory-type checker, §4.3) and `fix_psimpl`
  (`interactive_invs`, §4.9, and a simplifier fix). The s390x, CHERIoT, SH-2,
  OKI 66k and ARMv6-M models received the `marchtyps` declaration that the
  memory-type checker requires.
* **Added** `Picinae_armv6m.v` and `Picinae_memsolve.v` from the `timing` branch,
  without merging that branch. In `memsolve`, two blanket `try lia` calls were
  restricted to the goals they close. Before this change the file needed more than
  5 GB; it now checks in seconds.
* **One Picinae for all campaigns.** Grok-bot's proofs had used a vendored copy of
  Picinae that differed only by the `R_DCZID_EL0` register. That register is now
  in `Picinae_armv8.v`, and `coqettu/grok-bot/aarch64/picinae/` holds symlinks to
  the root sources.
* **Load paths.** Each campaign maps `artifact/picinae-core` (only the core) to
  `Picinae`. The old mapping covered the whole repository, which made same-named
  files of different campaigns ambiguous to `Require`.
* **Build files.** `coqettu/kimi/armv7` and `coqettu/codex/x86` now have
  dependency-ordered Makefiles. Every campaign caps each Rocq process at 8 GB.
* The evaluation consists of the campaign directories above. The earlier
  stand-alone examples in `Examples/*.v` predate it and are not built by
  `build_all.sh`.
