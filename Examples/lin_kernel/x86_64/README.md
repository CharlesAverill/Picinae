# Reproducing the Linux 6.18.67 x86_64 proofs

## 1. Build the kernel

`build/build_kernel.sh [WORKDIR]` does the following:

- downloads `linux-6.18.67.tar.xz` from cdn.kernel.org and verifies it against `sha256sums.asc`;
- configures the kernel from `x86_64_defconfig`, turning off tracing, mitigation and sanitizer
  instrumentation and turning on the needed lib/ options;
- builds `vmlinux` and writes its sha256.

It was run on Ubuntu 22.04 with gcc 11.4.0.

To check the result:

- Compare the produced `.config` with `build/config-6.18.67`.
- Compare the hash with `build/vmlinux.sha256` (`2a27feaf…`). The proof headers cite this
  hash. A different compiler gives different code and a different hash.

## 2. Lift the functions

This needs Windows PowerShell, Ghidra 12.1 with PyGhidra, and JDK 21. Patch the Ghidra x86
SLEIGH module with
`../../claude_glibc_2_44/lifter/sleigh/ghidra-12.1-x86-picinae.patch`, as described in
`../../claude_glibc_2_44/README.md`.

1. If Ghidra or the JDK are not at the default paths, set `LIFT_GHIDRA` to the Ghidra install
   directory and `JAVA_HOME` to the JDK.
2. Run `lifter/import.ps1 <path-to-vmlinux>` once. It imports and analyzes the vmlinux into a
   Ghidra project under `%USERPROFILE%\research\ghidra_projects`. Name the file
   `vmlinux-6.18.67`, because `lift.ps1` looks the program up by that name.
3. Run `lifter/lift.ps1 '<regex>'`, for example `lifter/lift.ps1 '^(strlen|strnlen)$'`. It lifts
   the matching functions with the patched pcode2coq in `../../claude_glibc_2_44/lifter` and
   writes `programs/lk_<fn>_amd64.v`.

The lifted files should match the committed ones in `programs/`.

## 3. Check the proofs

This needs Rocq 9 (tested with 9.1.0 on OCaml 5.2.0).

1. Build Picinae from the repository root with `make`. You need at least `Picinae_amd64.vo`.
2. Build the shared amd64 libraries the proofs import. Run these commands from
   `Examples/claude_glibc_2_44`, in this order:

   ```
   rocq c -R ../.. Picinae amd64_common.v
   rocq c -R ../.. Picinae amd64_cstring.v
   rocq c -R ../.. Picinae amd64_simd.v
   rocq c -R ../.. Picinae amd64_avx2.v
   ```

3. Build the lifted programs and the proofs, from `proofs/`:

   ```
   make -j4
   ```

   To compile one file under a memory cap instead, run `bash rc.sh <file.v> [GB]`.
   The cap defaults to 8 GB. A few proofs need about 5.5 GB.
