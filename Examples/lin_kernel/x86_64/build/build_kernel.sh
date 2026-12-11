#!/bin/bash
# Build the x86_64 Linux 6.18.67 vmlinux whose functions are lifted here.
# Run in WSL distro "Ubuntu" (22.04, gcc 11.4; has flex/bison/libelf/libssl).
#   bash build_kernel.sh [WORKDIR]      (default ~/linux_pure)
set -euo pipefail
VER=6.18.67
WORK=${1:-$HOME/linux_pure}
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$WORK"; cd "$WORK"
if [ ! -d linux-$VER ]; then
  curl -fLO https://cdn.kernel.org/pub/linux/kernel/v6.x/linux-$VER.tar.xz
  curl -fsLO https://cdn.kernel.org/pub/linux/kernel/v6.x/sha256sums.asc
  grep " linux-$VER.tar.xz\$" sha256sums.asc | sha256sum -c -
  tar xf linux-$VER.tar.xz
fi
cd linux-$VER
make -s x86_64_defconfig
# Turn off everything that inserts calls/instructions into every function or
# patches code at boot, so lib/ functions lift as the plain compiled C.
./scripts/config \
  -d FTRACE -d FUNCTION_TRACER -d DYNAMIC_FTRACE -d KPROBES \
  -d MITIGATION_RETHUNK -d MITIGATION_RETPOLINE -d MITIGATION_UNRET_ENTRY \
  -d MITIGATION_CALL_DEPTH_TRACKING -d MITIGATION_SRSO -d MITIGATION_IBPB_ENTRY \
  -d MITIGATION_SLS -d MITIGATION_PAGE_TABLE_ISOLATION \
  -d X86_KERNEL_IBT -d CFI_CLANG -d CFI \
  -d FORTIFY_SOURCE -d STACKPROTECTOR -d STACKPROTECTOR_STRONG \
  -d KASAN -d KCSAN -d UBSAN -d KCOV -d GCOV_KERNEL -d KMSAN \
  -d INIT_STACK_ALL_PATTERN -d INIT_STACK_ALL_ZERO -e INIT_STACK_NONE \
  -d DEBUG_INFO_BTF -d MODULE_SIG -d SYSTEM_TRUSTED_KEYRING \
  -e DEBUG_INFO_DWARF5 -d DEBUG_INFO_REDUCED \
  -e CC_OPTIMIZE_FOR_PERFORMANCE \
  -e CRC32 -e CRC16 -e CRC_CCITT -e CRC_ITU_T -e CRC7 -e CRC8 -e CRC4 -e CRC64 -e CRC_T10DIF \
  -e XXHASH -e GLOB -e BCH -e REED_SOLOMON -e LINEAR_RANGES -e PACKING -e UCS2_STRING \
  -e INTERVAL_TREE -e LIBCRC32C \
  -e CRYPTO_LIB_SHA256 -e CRYPTO_LIB_SHA1 -e CRYPTO_LIB_BLAKE2S -e CRYPTO_LIB_CHACHA \
  -e CRYPTO_LIB_POLY1305 -e CRYPTO_LIB_CURVE25519 -e CRYPTO_LIB_AES -e CRYPTO_LIB_UTILS
make -s olddefconfig
cp .config "$HERE/config-$VER"
time make -j"$(nproc)" vmlinux 2>&1 | tail -20
sha256sum vmlinux | tee "$HERE/vmlinux.sha256"
# Report options the config refused to drop (they would change the lifted code).
for o in FTRACE MITIGATION_RETHUNK MITIGATION_RETPOLINE X86_KERNEL_IBT FORTIFY_SOURCE STACKPROTECTOR KASAN UBSAN; do
  grep -q "^CONFIG_$o=y" .config && echo "WARNING: CONFIG_$o still set"
done; echo BUILD_DONE
