#!/usr/bin/env python3
"""Generate proofs/<fn>_proof.v for straight-line leaf functions (Grok Bot /
agent coqettu).  usage: gen_leaf.py <outdir> [fn ...]
Each entry: C source, spec sentence, X0 result (None = void / not stated),
memory after (Coq expression), extra closing tactic."""
import sys, re
syms = {}
for l in open('/tmp/grok_syms.txt'):
    a, sz, n = l.split(); syms[n] = (int(a, 16), int(sz))

Q = lambda off: f"a + {off}" if off else "a"
def get(fn, w, off, ty, field):
    W = {'D': 'Ⓓ', 'Q': 'Ⓠ'}[w]
    return dict(c=f"int {fn}(const {ty} *a, ... *b) {{ *b = a->{field}; return 0; }}",
                x0="0", mem=f"mem [{W} b := mem {W}[{Q(off)}]]",
                io=f"stores the {32 if w=='D' else 64}-bit field {field} (offset {off}) of *a to *b and returns 0")

T = {
 '__fbufsize': dict(c="size_t __fbufsize(FILE *f) { return f->buf_size; }", x0="mem Ⓠ[a + 96]", mem="mem",
     io="returns the 64-bit field buf_size (offset 96) of the FILE"),
 'dirfd': dict(c="int dirfd(DIR *d) { return d->fd; }", x0="mem Ⓓ[a + 8]", mem="mem",
     io="returns the 32-bit field fd (offset 8) of the DIR"),
 'telldir': dict(c="long telldir(DIR *dir) { return dir->tell; }", x0="mem Ⓠ[a]", mem="mem",
     io="returns the 64-bit field tell (offset 0) of the DIR"),
 'aio_return': dict(c="ssize_t aio_return(struct aiocb *cb) { return cb->__ret; }", x0="mem Ⓠ[a + 120]", mem="mem",
     io="returns the 64-bit field __ret (offset 120) of the aiocb"),
 'sigisemptyset': dict(c="int sigisemptyset(const sigset_t *set) { ... return !memcmp(set, &zero, _NSIG/8); }  (_NSIG/8 = 8 bytes: one 64-bit compare)",
     x0="if mem Ⓠ[a] =? 0 then 1 else 0", mem="mem", io="returns 1 if the 64-bit signal mask at a is zero, else 0"),
 'sigandset': dict(c="int sigandset(sigset_t *dest, const sigset_t *left, const sigset_t *right ) -- dest = left AND right, word-wise over _NSIG/8 = 8 bytes; return 0",
     x0="0", mem="mem [Ⓠ a := mem Ⓠ[b] .& mem Ⓠ[c]]", io="stores the 64-bit AND of the masks at left and right to *dest and returns 0"),
 'sigorset': dict(c="int sigorset(sigset_t *dest, const sigset_t *left, const sigset_t *right ) -- dest = left OR right, word-wise over _NSIG/8 = 8 bytes; return 0",
     x0="0", mem="mem [Ⓠ a := mem Ⓠ[b] .| mem Ⓠ[c]]", io="stores the 64-bit OR of the masks at left and right to *dest and returns 0"),
 'cfgetospeed': dict(c="speed_t cfgetospeed(const struct termios *tio) { return tio->c_cflag & CBAUD; }  (CBAUD = 0x100f)",
     x0="mem Ⓓ[a + 8] .& 4111", mem="mem", io="returns c_cflag (offset 8) AND CBAUD (0x100f)"),
 'cfgetispeed': dict(c="speed_t cfgetispeed(const struct termios *tio) { return (tio->c_cflag & CIBAUD) / (CIBAUD/CBAUD); }  (CIBAUD = 0x100f0000, so this is bits 16..31 of c_cflag AND 0x100f; compiled as a halfword load at offset 10)",
     x0="mem Ⓦ[a + 10] .& 4111", mem="mem", io="returns the upper halfword of c_cflag (bytes 10..11) AND 0x100f"),
 'pthread_attr_getdetachstate': get('pthread_attr_getdetachstate','D',24,'pthread_attr_t','_a_detach'),
 'pthread_attr_getguardsize': get('pthread_attr_getguardsize','Q',8,'pthread_attr_t','_a_guardsize'),
 'pthread_attr_getinheritsched': get('pthread_attr_getinheritsched','D',28,'pthread_attr_t','_a_sched'),
 'pthread_attr_getschedparam': get('pthread_attr_getschedparam','D',36,'pthread_attr_t','_a_prio (stored to param->sched_priority)'),
 'pthread_attr_getschedpolicy': get('pthread_attr_getschedpolicy','D',32,'pthread_attr_t','_a_policy'),
 'pthread_attr_getstacksize': get('pthread_attr_getstacksize','Q',0,'pthread_attr_t','_a_stacksize'),
 'pthread_rwlockattr_getpshared': get('pthread_rwlockattr_getpshared','D',0,'pthread_rwlockattr_t','__attr[0]'),
 'posix_spawnattr_getpgroup': get('posix_spawnattr_getpgroup','D',4,'posix_spawnattr_t','__pgrp'),
 'posix_spawnattr_getflags': dict(c="int posix_spawnattr_getflags(const posix_spawnattr_t *attr, short *flags) { *flags = attr->__flags; return 0; }",
     x0="0", mem="mem [Ⓦ b := mem Ⓓ[a]]", io="stores the low 16 bits of __flags (offset 0) to the short *b and returns 0"),
 'pthread_attr_setschedpolicy': dict(c="int pthread_attr_setschedpolicy(pthread_attr_t *a, int policy) { a->_a_policy = policy; return 0; }",
     x0="0", mem="mem [Ⓓ a + 32 := b]", io="stores policy (W1) to offset 32 and returns 0"),
 'posix_spawnattr_setpgroup': dict(c="int posix_spawnattr_setpgroup(posix_spawnattr_t *attr, pid_t pgrp) { attr->__pgrp = pgrp; return 0; }",
     x0="0", mem="mem [Ⓓ a + 4 := b]", io="stores pgrp (W1) to offset 4 and returns 0"),
 'pthread_attr_setschedparam': dict(c="int pthread_attr_setschedparam(pthread_attr_t *a, const struct sched_param *param) { a->_a_prio = param->sched_priority; return 0; }",
     x0="0", mem="mem [Ⓓ a + 36 := mem Ⓓ[b]]", io="copies the 32-bit sched_priority at *param to offset 36 and returns 0"),
 'posix_spawn_file_actions_init': dict(c="int posix_spawn_file_actions_init(posix_spawn_file_actions_t *fa) { fa->__actions = 0; return 0; }",
     x0="0", mem="mem [Ⓠ a + 8 := 0]", io="zeroes the 64-bit pointer __actions (offset 8) and returns 0"),
 'pthread_barrierattr_init': dict(c="int pthread_barrierattr_init(pthread_barrierattr_t *a) { *a = (pthread_barrierattr_t){0}; return 0; }",
     x0="0", mem="mem [Ⓓ a := 0]", io="zeroes the 4-byte attribute object and returns 0"),
 'pthread_condattr_init': dict(c="int pthread_condattr_init(pthread_condattr_t *a) { *a = (pthread_condattr_t){0}; return 0; }",
     x0="0", mem="mem [Ⓓ a := 0]", io="zeroes the 4-byte attribute object and returns 0"),
 'pthread_mutexattr_init': dict(c="int pthread_mutexattr_init(pthread_mutexattr_t *a) { *a = (pthread_mutexattr_t){0}; return 0; }",
     x0="0", mem="mem [Ⓓ a := 0]", io="zeroes the 4-byte attribute object and returns 0"),
 'pthread_spin_init': dict(c="int pthread_spin_init(pthread_spinlock_t *s, int shared) { return *s = 0; }",
     x0="0", mem="mem [Ⓓ a := 0]", io="sets the 32-bit lock word to 0 (unlocked) and returns 0"),
 'pthread_rwlockattr_init': dict(c="int pthread_rwlockattr_init(pthread_rwlockattr_t *a) { *a = (pthread_rwlockattr_t){0}; return 0; }",
     x0="0", mem="mem [Ⓠ a := 0]", io="zeroes the 8-byte attribute object and returns 0"),
 'pthread_attr_getscope': dict(c="int pthread_attr_getscope(const pthread_attr_t *restrict a, int *restrict scope) { *scope = PTHREAD_SCOPE_SYSTEM; return 0; }  (PTHREAD_SCOPE_SYSTEM = 0)",
     x0="0", mem="mem [Ⓓ b := 0]", io="stores PTHREAD_SCOPE_SYSTEM (0) to *scope and returns 0"),
 'pthread_condattr_getclock': dict(c="int pthread_condattr_getclock(const pthread_condattr_t *restrict a, clockid_t *restrict clk) { *clk = a->__attr & 0x7fffffff; return 0; }",
     x0="0", mem="mem [Ⓓ b := mem Ⓓ[a] .& 2147483647]", io="stores __attr AND 0x7fffffff to *clk and returns 0"),
 'pthread_condattr_getpshared': dict(c="int pthread_condattr_getpshared(const pthread_condattr_t *restrict a, int *restrict pshared) { *pshared = a->__attr>>31; return 0; }",
     x0="0", mem="mem [Ⓓ b := mem Ⓓ[a] >> 31]", io="stores bit 31 of __attr to *pshared and returns 0"),
 'pthread_mutexattr_getprotocol': dict(c="int pthread_mutexattr_getprotocol(const pthread_mutexattr_t *restrict a, int *restrict protocol) { *protocol = a->__attr / 8U % 2; return 0; }",
     x0="0", mem="mem [Ⓓ b := (mem Ⓓ[a] >> 3) mod 2]", io="stores bit 3 of __attr to *protocol and returns 0"),
 'pthread_mutexattr_getpshared': dict(c="int pthread_mutexattr_getpshared(const pthread_mutexattr_t *restrict a, int *restrict pshared) { *pshared = a->__attr / 128U % 2; return 0; }",
     x0="0", mem="mem [Ⓓ b := (mem Ⓓ[a] >> 7) mod 2]", io="stores bit 7 of __attr to *pshared and returns 0"),
 'pthread_mutexattr_getrobust': dict(c="int pthread_mutexattr_getrobust(const pthread_mutexattr_t *restrict a, int *restrict robust) { *robust = a->__attr / 4U % 2; return 0; }",
     x0="0", mem="mem [Ⓓ b := (mem Ⓓ[a] >> 2) mod 2]", io="stores bit 2 of __attr to *robust and returns 0"),
 'pthread_mutexattr_gettype': dict(c="int pthread_mutexattr_gettype(const pthread_mutexattr_t *restrict a, int *restrict type) { *type = a->__attr & 3; return 0; }",
     x0="0", mem="mem [Ⓓ b := mem Ⓓ[a] .& 3]", io="stores __attr AND 3 to *type and returns 0"),
 'sem_getvalue': dict(c="int sem_getvalue(sem_t *restrict sem, int *restrict valp) { a_barrier(); int val = sem->__val[0]; *valp = val & SEM_VALUE_MAX; return 0; }  (SEM_VALUE_MAX = 0x7fffffff)",
     x0="0", mem="mem [Ⓓ b := mem Ⓓ[a] .& 2147483647]", io="stores the semaphore count AND 0x7fffffff to *valp and returns 0"),
 'pthread_barrierattr_getpshared': dict(c="int pthread_barrierattr_getpshared(const pthread_barrierattr_t *restrict a, int *restrict pshared) { *pshared = !!a->__attr; return 0; }",
     x0="0", mem="mem [Ⓓ b := if mem Ⓓ[a] =? 0 then 0 else 1]", io="stores (__attr != 0) to *pshared and returns 0"),
 '__fseterr': dict(c="void __fseterr(FILE *f) { f->flags |= F_ERR; }  (F_ERR = 32)",
     x0=None, mem="mem [Ⓓ a := mem Ⓓ[a] .| 32]", io="sets bit F_ERR (32) in the 32-bit flags word at offset 0"),
 '__freadptrinc': dict(c="void __freadptrinc(FILE *f, size_t inc) { f->rpos += inc; }",
     x0=None, mem="mem [Ⓠ a + 8 := mem Ⓠ[a + 8] ⊕ b]", io="adds inc (X1) to the 64-bit read pointer rpos at offset 8, modulo 2^64"),
 '__flbf': dict(c="int __flbf(FILE *f) { return f->lbf >= 0; }",
     x0="if mem Ⓓ[a + 144] <? 2^31 then 1 else 0", mem="mem", extra="all: rewrite (N.add_comm 144 a); apply lnot32_sign, getmem_lt; lia.", io="returns 1 if the 32-bit field lbf (offset 144) is non-negative, else 0"),
 '__freadable': dict(c="int __freadable(FILE *f) { return !(f->flags & F_NORD); }  (F_NORD = 4; compiled as a 64-bit load of the first word, testing bit 2, which is bit 2 of byte 0)",
     x0="if N.testbit (mem Ⓑ[a]) 2 then 0 else 1", mem="mem", extra="all: apply bit_not.", io="returns 0 if F_NORD (bit 2) of the flags word at offset 0 is set, else 1"),
 '__fwritable': dict(c="int __fwritable(FILE *f) { return !(f->flags & F_NOWR); }  (F_NOWR = 8; compiled as a 64-bit load of the first word, testing bit 3, which is bit 3 of byte 0)",
     x0="if N.testbit (mem Ⓑ[a]) 3 then 0 else 1", mem="mem", extra="all: apply bit_not.", io="returns 0 if F_NOWR (bit 3) of the flags word at offset 0 is set, else 1"),
}

SETC = {'pthread_attr_setdetachstate': 'int pthread_attr_setdetachstate(pthread_attr_t *a, int state) { if (state > 1U) return EINVAL; a->_a_detach = state; return 0; }', 'pthread_attr_setinheritsched': 'int pthread_attr_setinheritsched(pthread_attr_t *a, int inherit) { if (inherit > 1U) return EINVAL; a->_a_sched = inherit; return 0; }', 'pthread_rwlockattr_setpshared': 'int pthread_rwlockattr_setpshared(pthread_rwlockattr_t *a, int pshared) { if (pshared > 1U) return EINVAL; a->__attr[0] = pshared; return 0; }', 'pthread_attr_setguardsize': 'int pthread_attr_setguardsize(pthread_attr_t *a, size_t size) { if (size > SIZE_MAX/8) return EINVAL; a->_a_guardsize = size; return 0; }'}
def set_(fn, off, chk, lim, w="Ⓓ", val="b"):
    return dict(c=SETC.get(fn, f"int {fn}(... *a, int v) {{ if (v > {lim}U) return EINVAL; a->field = v; return 0; }}"),
        x0=f"if {chk} then 0 else 22", mem=f"if {chk} then mem [{w} {Q(off)} := {val}] else mem",
        io=f"returns EINVAL (22) if the value (W1) exceeds {lim}; otherwise stores it at offset {off} and returns 0")
Z6 = "mem [Ⓠ a := 0] [Ⓠ a + 8 := 0] [Ⓠ a + 16 := 0] [Ⓠ a + 24 := 0] [Ⓠ a + 32 := 0]"
T.update({
 'mbsinit': dict(c="int mbsinit(const mbstate_t *st) { return !st || !st[0] (as unsigned); }",
     x0="if a =? 0 then 1 else if mem Ⓓ[a] =? 0 then 1 else 0", mem="mem",
     io="returns 1 if st is NULL or the 32-bit state word is 0, else 0"),
 '__freadahead': dict(c="size_t __freadahead(FILE *f) { return f->rend ? f->rend - f->rpos : 0; }",
     x0="if mem Ⓠ[a + 16] =? 0 then 0 else mem Ⓠ[a + 16] ⊖ mem Ⓠ[a + 8]", mem="mem",
     io="returns rend - rpos (offsets 16, 8; modulo 2^64) if rend is non-null, else 0"),
 '__fpending': dict(c="size_t __fpending(FILE *f) { return f->wend ? f->wpos - f->wbase : 0; }",
     x0="if mem Ⓠ[a + 32] =? 0 then 0 else mem Ⓠ[a + 40] ⊖ mem Ⓠ[a + 56]", mem="mem",
     io="returns wpos - wbase (offsets 40, 56; modulo 2^64) if wend (offset 32) is non-null, else 0"),
 '__freading': dict(c="int __freading(FILE *f) { return (f->flags & F_NOWR) || f->rend; }  (F_NOWR = 8; bit 3 of the flags word is bit 3 of its byte 0)",
     x0="if N.testbit (mem Ⓑ[a]) 3 then 1 else if mem Ⓠ[a + 16] =? 0 then 0 else 1", mem="mem",
     io="returns 1 if F_NOWR (bit 3 of flags) is set or rend (offset 16) is non-null, else 0"),
 '__fwriting': dict(c="int __fwriting(FILE *f) { return (f->flags & F_NORD) || f->wend; }  (F_NORD = 4; bit 2 of the flags word is bit 2 of its byte 0)",
     x0="if N.testbit (mem Ⓑ[a]) 2 then 1 else if mem Ⓠ[a + 32] =? 0 then 0 else 1", mem="mem",
     io="returns 1 if F_NORD (bit 2 of flags) is set or wend (offset 32) is non-null, else 0"),
 'pthread_attr_setdetachstate': set_('pthread_attr_setdetachstate', 24, "b mod 2^32 <=? 1", 1),
 'pthread_attr_setinheritsched': set_('pthread_attr_setinheritsched', 28, "b mod 2^32 <=? 1", 1),
 'pthread_rwlockattr_setpshared': set_('pthread_rwlockattr_setpshared', 0, "b mod 2^32 <=? 1", 1),
 'pthread_attr_setguardsize': set_('pthread_attr_setguardsize', 8, "b <=? 2305843009213693951", "SIZE_MAX/8", "Ⓠ"),
 'cnd_init': dict(c="int cnd_init(cnd_t *c) { *c = (cnd_t){ 0 }; return thrd_success; }  (48 bytes)",
     x0="0", mem=Z6 + " [Ⓠ a + 40 := 0]", io="zeroes the 48-byte cnd_t and returns thrd_success (0)"),
 'pthread_mutex_init': dict(c="int pthread_mutex_init(pthread_mutex_t *restrict m, const pthread_mutexattr_t *restrict a) { *m = (pthread_mutex_t){0}; if (a) m->_m_type = a->__attr; return 0; }",
     x0="0", mem=f"if b =? 0 then {Z6} else ({Z6}) [Ⓓ a := ({Z6}) Ⓓ[b]]",
     io="zeroes the 40-byte mutex and, if attr is non-null, copies the 32-bit attribute word into _m_type (offset 0) (read after the zeroing), and returns 0"),
 'pthread_attr_getstack': dict(c="int pthread_attr_getstack(const pthread_attr_t *restrict a, void **restrict addr, size_t *restrict size) { if (!a->_a_stackaddr) return EINVAL; *size = a->_a_stacksize; *addr = a->_a_stackaddr - *size (as a pointer); return 0; }",
     x0="if mem Ⓠ[a + 16] =? 0 then 22 else 0",
     mem="if mem Ⓠ[a + 16] =? 0 then mem else mem [Ⓠ c := mem Ⓠ[a]] [Ⓠ b := mem Ⓠ[a + 16] ⊖ mem Ⓠ[a]]",
     io="returns EINVAL (22) if _a_stackaddr (offset 16) is null; else stores _a_stacksize (offset 0) to *size, _a_stackaddr - _a_stacksize to *addr, and returns 0"),
})

SETC.update({
 "pthread_mutexattr_settype": "int pthread_mutexattr_settype(pthread_mutexattr_t *a, int type) { if ((unsigned)type > 2) return EINVAL; a->__attr = (a->__attr & ~3) | type; return 0; }",
 "pthread_mutexattr_setpshared": "int pthread_mutexattr_setpshared(pthread_mutexattr_t *a, int pshared) { if (pshared > 1U) return EINVAL; a->__attr &= ~128U; a->__attr |= pshared<<7; return 0; }",
 "pthread_condattr_setpshared": "int pthread_condattr_setpshared(pthread_condattr_t *a, int pshared) { if (pshared > 1U) return EINVAL; a->__attr &= 0x7fffffff; a->__attr |= (unsigned)pshared<<31; return 0; }",
 "pthread_barrierattr_setpshared": "int pthread_barrierattr_setpshared(pthread_barrierattr_t *a, int pshared) { if (pshared > 1U) return EINVAL; a->__attr = pshared ? INT_MIN : 0; return 0; }",
})
T.update({
 'pthread_mutexattr_settype': set_('pthread_mutexattr_settype', 0, "b mod 2^32 <=? 2", 2, "Ⓓ", "N.lor (N.land (mem Ⓓ[a]) 0xfffffffc) (b mod 2^32)"),
 'pthread_mutexattr_setpshared': set_('pthread_mutexattr_setpshared', 0, "b mod 2^32 <=? 1", 1, "Ⓓ", "(mem Ⓓ[a] .& 4294967167) .| (b << 7)"),
 'pthread_condattr_setpshared': set_('pthread_condattr_setpshared', 0, "b mod 2^32 <=? 1", 1, "Ⓓ", "(mem Ⓓ[a] .& 2147483647) .| (b << 31)"),
 'pthread_barrierattr_setpshared': set_('pthread_barrierattr_setpshared', 0, "b mod 2^32 <=? 1", 1, "Ⓓ", "b << 31"),
 'pthread_getcpuclockid': dict(c="int pthread_getcpuclockid(pthread_t t, clockid_t *clockid) { *clockid = (-t->tid-1)*8U + 6; return 0; }",
     x0="0", mem="mem [Ⓓ b := 6 + (N.lnot (mem Ⓓ[32 + a]) 29 << 3)]",
     io="stores the CPU-time clock id (~tid)*8+6 mod 2^32 (tid = 32-bit field at offset 32; written as the binary computes it: 6 + (29-bit complement of tid) shifted left 3, truncated to 32 bits by the store) to *clockid and returns 0"),
 'mtx_init': dict(c="int mtx_init(mtx_t *m, int type) { *m = (mtx_t){ ._m_type = ((type&mtx_recursive) ? PTHREAD_MUTEX_RECURSIVE : PTHREAD_MUTEX_NORMAL) }; return thrd_success; }",
     x0="0", mem="mem [Ⓠ a := 0] [Ⓠ a + 8 := 0] [Ⓓ a := N.land b 1] [Ⓠ a + 16 := 0] [Ⓠ a + 24 := 0] [Ⓠ a + 32 := 0]",
     io="zeroes the 40-byte mutex, sets _m_type (offset 0, 32-bit) to type AND 1, and returns thrd_success (0)"),
 '__libc_current_sigrtmax': dict(c="int __libc_current_sigrtmax() { return _NSIG-1; }", x0="64", mem="mem", io="returns 64"),
 '__libc_current_sigrtmin': dict(c="int __libc_current_sigrtmin() { return 35; }", x0="35", mem="mem", io="returns 35"),
 'pthread_attr_setstacksize': dict(c="int pthread_attr_setstacksize(pthread_attr_t *a, size_t size) { if (size-PTHREAD_STACK_MIN > SIZE_MAX/4) return EINVAL; a->_a_stackaddr = 0; a->_a_stacksize = size; return 0; }",
     x0="if b =? 4611686018427389951 then 0 else if 4611686018427387903 <=? b ⊖ 2^11 then 22 else 0", mem="if b =? 4611686018427389951 then mem [Ⓠ a := b] [Ⓠ a + 16 := 0] else if 4611686018427387903 <=? b ⊖ 2^11 then mem else mem [Ⓠ a := b] [Ⓠ a + 16 := 0]",
     io="returns EINVAL (22) unless (size - 2048) mod 2^64 is at most SIZE_MAX/4 (stated as the binary tests it: size = 2048 + SIZE_MAX/4, or (size - 2048) mod 2^64 below SIZE_MAX/4); otherwise stores size at offset 0, clears the stack address at offset 16, and returns 0"),
 'pthread_attr_setstack': dict(c="int pthread_attr_setstack(pthread_attr_t *a, void *addr, size_t size) { if (size-PTHREAD_STACK_MIN > SIZE_MAX/4) return EINVAL; a->_a_stackaddr = (size_t)addr + size; a->_a_stacksize = size; return 0; }",
     x0="if c =? 4611686018427389951 then 0 else if 4611686018427387903 <=? c ⊖ 2^11 then 22 else 0", mem="if c =? 4611686018427389951 then mem [Ⓠ a := c] [Ⓠ a + 16 := b ⊕ c] else if 4611686018427387903 <=? c ⊖ 2^11 then mem else mem [Ⓠ a := c] [Ⓠ a + 16 := b ⊕ c]",
     io="returns EINVAL (22) unless (size - 2048) mod 2^64 is at most SIZE_MAX/4 (stated as the binary tests it: size = 2048 + SIZE_MAX/4, or (size - 2048) mod 2^64 below SIZE_MAX/4); otherwise stores size at offset 0, addr+size (mod 2^64) at offset 16, and returns 0"),
 'pthread_attr_setscope': dict(c="int pthread_attr_setscope(pthread_attr_t *a, int scope) { switch (scope) { case PTHREAD_SCOPE_SYSTEM: return 0; case PTHREAD_SCOPE_PROCESS: return ENOTSUP; default: return EINVAL; } }",
     x0="if b mod 2^32 =? 0 then 0 else if b mod 2^32 =? 1 then 95 else 22", mem="mem",
     io="returns 0 for PTHREAD_SCOPE_SYSTEM (0), ENOTSUP (95) for PTHREAD_SCOPE_PROCESS (1), else EINVAL (22); memory unchanged"),
 '__freadptr': dict(c="const char *__freadptr(FILE *f, size_t *sizep) { if (f->rpos == f->rend) return 0; *sizep = f->rend - f->rpos; return the pointer f->rpos; }",
     x0="if mem Ⓠ[a + 8] =? mem Ⓠ[a + 16] then 0 else (mem [Ⓠ b := mem Ⓠ[a + 16] ⊖ mem Ⓠ[a + 8]]) Ⓠ[a + 8]",
     mem="if mem Ⓠ[a + 8] =? mem Ⓠ[a + 16] then mem else mem [Ⓠ b := mem Ⓠ[a + 16] ⊖ mem Ⓠ[a + 8]]",
     io="returns 0 if rpos (offset 8) equals rend (offset 16); else stores rend - rpos to *sizep and returns rpos, re-read after that store as the binary does"),
})

Z48 = "mem [Ⓠ a := 0] [Ⓠ a + 8 := 0] [Ⓠ a + 16 := 0] [Ⓠ a + 24 := 0] [Ⓠ a + 32 := 0] [Ⓠ a + 40 := 0]"
T.update({
 'pthread_cond_init': dict(c="int pthread_cond_init(pthread_cond_t *restrict c, const pthread_condattr_t *restrict a) { *c = (pthread_cond_t){0}; if (a) { c->_c_clock = a->__attr & 0x7fffffff; if (a->__attr>>31) c->_c_shared = the pointer -1; } return 0; }",
     x0="0", mem=f"if b =? 0 then {Z48} else if N.testbit (({Z48}) Ⓓ[b]) 31 then ({Z48}) [Ⓓ a + 16 := ({Z48}) Ⓓ[b] .& 2147483647] [Ⓠ a := 18446744073709551615] else ({Z48}) [Ⓓ a + 16 := ({Z48}) Ⓓ[b] .& 2147483647]",
     io="zeroes the 48-byte condition variable; if attr is non-null, reads its 32-bit word (after the zeroing), stores its low 31 bits as _c_clock (offset 16) and, if bit 31 is set, stores -1 as _c_shared (offset 0); returns 0"),
 'pthread_barrier_init': dict(c="int pthread_barrier_init(pthread_barrier_t *restrict b, const pthread_barrierattr_t *restrict a, unsigned count) { if (count-1 > INT_MAX-1) return EINVAL; *b = (pthread_barrier_t){ ._b_limit = count-1 | (a?a->__attr:0) }; return 0; }",
     x0="if (c mod 2^32 =? 0) || (2^31 <=? c mod 2^32) then 22 else 0",
     mem="if (c mod 2^32 =? 0) || (2^31 <=? c mod 2^32) then mem else mem [Ⓠ a := 0] [Ⓠ a + 8 := 0] [Ⓓ a + 8 := (c ⊖ 1) .| (if b =? 0 then 0 else mem Ⓓ[b])] [Ⓠ a + 16 := 0] [Ⓠ a + 24 := 0]",
     io="returns EINVAL (22) if count, as a signed 32-bit int, is not positive; otherwise zeroes the 32-byte barrier, stores (count-1) OR the attribute word (0 if attr is null, read before the zeroing) as the 32-bit _b_limit at offset 8, and returns 0"),
 'inet_netof': dict(c="in_addr_t inet_netof(struct in_addr in) { uint32_t h = in.s_addr; if (h>>24 < 128) return h >> 24; if (h>>24 < 192) return h >> 16; return h >> 8; }",
     x0="if (a >> 31) mod 2 =? 0 then a mod 2^32 >> 24 else if a mod 2^32 >> 24 <=? 191 then a mod 2^32 >> 16 else a mod 2^32 >> 8", mem="mem", extra="all: try (match goal with H: (_ =? _) = _ |- _ => rewrite H end).",
     io="returns the network part of the 32-bit address in W0 by class (A = bit 31 clear: h>>24; B = top byte at most 191: h>>16; else h>>8)"),
 'inet_lnaof': dict(c="in_addr_t inet_lnaof(struct in_addr in) { uint32_t h = in.s_addr; if (h>>24 < 128) return h & 0xffffff; if (h>>24 < 192) return h & 0xffff; return h & 0xff; }",
     x0="if (a >> 31) mod 2 =? 0 then a mod 2^24 else if a mod 2^32 >> 24 <=? 191 then a mod 2^16 else a mod 2^8", mem="mem", extra="all: try (match goal with H: (_ =? _) = _ |- _ => rewrite H end).",
     io="returns the local part of the 32-bit address in W0 by class (A = bit 31 clear: low 24 bits; B = top byte at most 191: low 16 bits; else low 8 bits)"),
 'inet_makeaddr': dict(c="struct in_addr inet_makeaddr(in_addr_t n, in_addr_t h) { if (n < 256) h |= n<<24; else if (n < 65536) h |= n<<16; else h |= n<<8; return (struct in_addr){ h }; }",
     x0="if a mod 2^32 <=? 255 then (b .| a << 24) mod 2^32 else if a mod 2^32 <=? 65535 then (b .| a << 16) mod 2^32 else (b .| a << 8) mod 2^32", mem="mem",
     io="returns h OR (n shifted left 24, 16 or 8 by the size of n), as a 32-bit value (each branch written in the form psimpl leaves; all equal (h .| n << k) mod 2^32)"),
})

def stubv(fn, decl, alias=""):
    return dict(c=decl + (f"  (same machine code as {alias})" if alias else ""), x0=None, mem="mem", io="does nothing and returns (no-op stub)")
def stub0(fn, decl, alias=""):
    return dict(c=decl + (f"  (same machine code as {alias})" if alias else ""), x0="0", mem="mem", io="returns 0 (a null pointer); memory unchanged")
T.update({
 'setutent': stubv('setutent', "void setutent(void) { }", "setutxent"),
 'setutxent': stubv('setutxent', "void setutxent(void) { }", "setutent"),
 'endutent': stubv('endutent', "void endutent(void) { }", "endutxent"),
 'endutxent': stubv('endutxent', "void endutxent(void) { }", "endutent"),
 'sethostent': stubv('sethostent', "void sethostent(int x) { }", "setnetent"),
 'setnetent': stubv('setnetent', "void setnetent(int x) { }", "sethostent"),
 'endhostent': stubv('endhostent', "void endhostent(void) { }", "endnetent"),
 'endnetent': stubv('endnetent', "void endnetent(void) { }", "endhostent"),
 'setservent': stubv('setservent', "void setservent(int stayopen) { }"),
 'endservent': stubv('endservent', "void endservent(void) { }"),
 'setspent': stubv('setspent', "void setspent(void) { }"),
 'endspent': stubv('endspent', "void endspent(void) { }"),
 'gethostent': stub0('gethostent', "struct hostent *gethostent(void) { return 0; }"),
 'getnetent': stub0('getnetent', "struct netent *getnetent(void) { return 0; }"),
 'getservent': stub0('getservent', "struct servent *getservent(void) { return 0; }"),
 'getspent': stub0('getspent', "struct spwd *getspent(void) { return 0; }"),
 'getutent': stub0('getutent', "struct utmp *getutent(void) { return 0; }", "getutxent"),
 'getutxent': stub0('getutxent', "struct utmpx *getutxent(void) { return 0; }", "getutent"),
 'ether_hostton': dict(c="int ether_hostton(const char *hostname, struct ether_addr *e) { return -1; }", x0="4294967295", mem="mem", io="returns -1 (W0 = 0xffffffff, upper half of X0 zero)"),
 'ether_line': dict(c="int ether_line(const char *l, struct ether_addr *e, char *hostname) { return -1; }", x0="4294967295", mem="mem", io="returns -1 (W0 = 0xffffffff, upper half of X0 zero)"),
 'endprotoent': dict(c="void endprotoent(void) { idx = 0; }  (static int idx at 0xc2ed4)", x0=None, mem="mem [Ⓓ 0x1c2ed4 := 0]", io="clears the 32-bit static index idx (ELF 0xc2ed4, Ghidra 0x1c2ed4)"),
 'setprotoent': dict(c="void setprotoent(int stayopen) { idx = 0; }  (static int idx at 0xc2ed4)", x0=None, mem="mem [Ⓓ 0x1c2ed4 := 0]", io="clears the 32-bit static index idx (ELF 0xc2ed4, Ghidra 0x1c2ed4)"),
 'srand': dict(c="void srand(unsigned s) { seed = s-1; }  (static uint64_t seed at 0xc2598)", x0=None, mem="mem [Ⓠ 0x1c2598 := msub 32 a 1]", io="stores s-1, computed in 32 bits and zero-extended, to the 64-bit static seed (ELF 0xc2598, Ghidra 0x1c2598)"),
 'cfmakeraw': dict(c="void cfmakeraw(struct termios *t) { t->c_iflag &= ~(IGNBRK|BRKINT|PARMRK|ISTRIP|INLCR|IGNCR|ICRNL|IXON); t->c_oflag &= ~OPOST; t->c_lflag &= ~(ECHO|ECHONL|ICANON|ISIG|IEXTEN); t->c_cflag &= ~(CSIZE|PARENB); t->c_cflag |= CS8; t->c_cc[VMIN] = 1; t->c_cc[VTIME] = 0; }",
     x0=None, mem="mem [Ⓠ a := mem Ⓠ[a] .& 0xfffffffefffffa14] [Ⓓ a + 8 := (mem Ⓓ[a + 8] .& 0xfffffecf) .| 0x30] [Ⓓ a + 12 := mem Ⓓ[a + 12] .& 0xffff7fb4] [Ⓦ a + 22 := 256]",
     io="clears the iflag/oflag bits (one 64-bit AND over offsets 0-7), clears CSIZE|PARENB and sets CS8 in c_cflag (offset 8), clears the lflag bits (offset 12), and writes VTIME=0, VMIN=1 (bytes 22-23 as the halfword 256)"),
 'posix_spawnattr_setflags': dict(c="int posix_spawnattr_setflags(posix_spawnattr_t *attr, short flags) { if (flags & ~all_flags) return EINVAL; attr->__flags = flags; return 0; }  (all_flags = 0xff)",
     x0="if scast 16 32 (b mod 2^16) <=? 255 then 0 else 22", mem="if scast 16 32 (b mod 2^16) <=? 255 then mem [Ⓓ a := scast 16 32 (b mod 2^16)] else mem",
     extra="all: rewrite ?N.shiftr_0_r in *; rewrite ?(mod_mod_pow2 b 16 32) in * by lia; rewrite ?scast_mod in *.", io="sign-extends the short flags; returns EINVAL (22) if any bit outside 0xff is set, else stores the flags at offset 0 and returns 0"),
 'pthread_condattr_setclock': dict(c="int pthread_condattr_setclock(pthread_condattr_t *a, clockid_t clk) { if (clk < 0 || clk-2U < 2) return EINVAL; a->__attr &= 0x80000000; a->__attr |= clk; return 0; }",
     x0="if slt 32 (b mod 2^32) 0 then 22 else if negb (1 <=? msub 32 b 2) || (b mod 2^32 =? 3) then 22 else 0", mem="if slt 32 (b mod 2^32) 0 then mem else if negb (1 <=? msub 32 b 2) || (b mod 2^32 =? 3) then mem else mem [Ⓓ a := (mem Ⓓ[a] .& 2^31) .| b]", extra="all: rewrite ?N.shiftr_0_r in *.",
     io="returns EINVAL (22) if clk is negative as a signed 32-bit int, or clk-2 (mod 2^32) is 0 or 1 (stated as the binary tests it: clk-2 below 1, or clk = 3); otherwise keeps only bit 31 of the attribute word, ORs in clk, and returns 0"),
})

T['pthread_cond_init']['mem'] = 'if b =? 0 then mem [Ⓠ a := 0] [Ⓠ 8 + a := 0] [Ⓠ 16 + a := 0] [Ⓠ 24 + a := 0] [Ⓠ 32 + a := 0] [Ⓠ 40 + a := 0] else if (mem [Ⓠ a := 0] [Ⓠ 8 + a := 0] [Ⓠ 16 + a := 0] [Ⓠ 24 + a := 0] [Ⓠ 32 + a := 0] [Ⓠ 40 + a := 0]) Ⓓ[b] >> 31 =? 0 then (mem [Ⓠ a := 0] [Ⓠ 8 + a := 0] [Ⓠ 16 + a := 0] [Ⓠ 24 + a := 0] [Ⓠ 32 + a := 0] [Ⓠ 40 + a := 0]) [Ⓓ 16 + a := (mem [Ⓠ a := 0] [Ⓠ 8 + a := 0] [Ⓠ 16 + a := 0] [Ⓠ 24 + a := 0] [Ⓠ 32 + a := 0] [Ⓠ 40 + a := 0]) Ⓓ[b] mod 2^31] else (mem [Ⓠ 8 + a := 0] [Ⓠ 16 + a := 0] [Ⓠ 24 + a := 0] [Ⓠ 32 + a := 0] [Ⓠ 40 + a := 0]) [Ⓓ 16 + a := (mem [Ⓠ a := 0] [Ⓠ 8 + a := 0] [Ⓠ 16 + a := 0] [Ⓠ 24 + a := 0] [Ⓠ 32 + a := 0] [Ⓠ 40 + a := 0]) Ⓓ[b] mod 2^31] [Ⓠ a := 18446744073709551615]'
T['pthread_cond_init']['io'] = "zeroes the 48-byte condition variable; if attr is non-null, reads its 32-bit word v (after the zeroing), stores v mod 2^31 (v AND 0x7fffffff) as _c_clock (offset 16) and, if bit 31 of v is set (v >> 31 nonzero), stores -1 as _c_shared (offset 0, which overwrites the zeroed first word); returns 0"
T['pthread_barrier_init']['x0'] = "if (c mod 2^32 =? 0) || slt 32 (c mod 2^32) 0 then 22 else 0"
T['pthread_barrier_init']['mem'] = "if (c mod 2^32 =? 0) || slt 32 (c mod 2^32) 0 then mem else if b =? 0 then mem [Ⓠ a := 0] [Ⓠ 8 + a := 0] [Ⓓ 8 + a := msub 32 c 1] [Ⓠ 16 + a := 0] [Ⓠ 24 + a := 0] else mem [Ⓠ a := 0] [Ⓠ 8 + a := 0] [Ⓓ 8 + a := msub 32 c 1 .| mem Ⓓ[b]] [Ⓠ 16 + a := 0] [Ⓠ 24 + a := 0]"
T['inet_makeaddr']['x0'] = "if a mod 2^32 <=? 255 then b mod 2^32 .| (a << 24) mod 2^32 else if a mod 2^32 <=? 65535 then (b .| a << 16) mod 2^32 else (b .| a << 8) mod 2^32"

T['rand'] = dict(c="int rand(void) { seed = 6364136223846793005ULL*seed + 1; return seed>>33; }  (static uint64_t seed at 0xc2598)",
     x0="(1 + mem Ⓠ[0x1c2598] * 6364136223846793005) mod 2^64 >> 33", mem="mem [Ⓠ 0x1c2598 := (1 + mem Ⓠ[0x1c2598] * 6364136223846793005) mod 2^64]",
     io="updates the 64-bit static seed (ELF 0xc2598, Ghidra 0x1c2598) to 6364136223846793005*seed + 1 mod 2^64 and returns the new seed shifted right 33")

T.update({
 '__cxa_finalize': stubv('__cxa_finalize', 'void __cxa_finalize(void *d) { }'),
 '_dl_debug_state': stubv('_dl_debug_state', 'void _dl_debug_state(void) { }'),
 'cnd_destroy': stubv('cnd_destroy', 'void cnd_destroy(cnd_t *c) { }  (no-op in musl)'),
 'mtx_destroy': stubv('mtx_destroy', 'void mtx_destroy(mtx_t *mtx) { }'),
 'updwtmp': stubv('updwtmp', 'void updwtmp(const char *f, const struct utmpx *u) { }'),
 'updwtmpx': stubv('updwtmpx', 'void updwtmpx(const char *f, const struct utmpx *u) { }'),
 '__fsetlocking': dict(c='int __fsetlocking(FILE *f, int type) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'ether_ntohost': dict(c='int ether_ntohost(char *hostname, const struct ether_addr *e) { return -1; }', x0='4294967295', mem='mem', io='returns 4294967295; memory unchanged'),
 'gethostid': dict(c='long gethostid() { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'getnetbyaddr': dict(c='struct netent *getnetbyaddr(uint32_t net, int type) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'getnetbyname': dict(c='struct netent *getnetbyname(const char *name) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'getutid': dict(c='struct utmpx *getutid(const struct utmpx *ut) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'getutxid': dict(c='struct utmpx *getutxid(const struct utmpx *ut) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'getutline': dict(c='struct utmpx *getutline(const struct utmpx *ut) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'getutxline': dict(c='struct utmpx *getutxline(const struct utmpx *ut) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'pututline': dict(c='struct utmpx *pututline(const struct utmpx *ut) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'pututxline': dict(c='struct utmpx *pututxline(const struct utmpx *ut) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'grantpt': dict(c='int grantpt(int fd) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'lckpwdf': dict(c='int lckpwdf() { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'ulckpwdf': dict(c='int ulckpwdf() { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'posix_spawnattr_destroy': dict(c='int posix_spawnattr_destroy(posix_spawnattr_t *attr) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'posix_spawnattr_getschedparam': dict(c='int posix_spawnattr_getschedparam(const posix_spawnattr_t *restrict attr, struct sched_param *restrict schedparam) { return ENOSYS; }', x0='38', mem='mem', io='returns 38; memory unchanged'),
 'posix_spawnattr_getschedpolicy': dict(c='int posix_spawnattr_getschedpolicy(const posix_spawnattr_t *restrict attr, int *restrict policy) { return ENOSYS; }', x0='38', mem='mem', io='returns 38; memory unchanged'),
 'posix_spawnattr_setschedparam': dict(c='int posix_spawnattr_setschedparam(posix_spawnattr_t *restrict attr, const struct sched_param *restrict schedparam) { return ENOSYS; }', x0='38', mem='mem', io='returns 38; memory unchanged'),
 'posix_spawnattr_setschedpolicy': dict(c='int posix_spawnattr_setschedpolicy(posix_spawnattr_t *attr, int policy) { return ENOSYS; }', x0='38', mem='mem', io='returns 38; memory unchanged'),
 'pthread_attr_destroy': dict(c='int pthread_attr_destroy(pthread_attr_t *a) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'pthread_barrierattr_destroy': dict(c='int pthread_barrierattr_destroy(pthread_barrierattr_t *a) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'pthread_condattr_destroy': dict(c='int pthread_condattr_destroy(pthread_condattr_t *a) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'pthread_mutexattr_destroy': dict(c='int pthread_mutexattr_destroy(pthread_mutexattr_t *a) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'pthread_rwlockattr_destroy': dict(c='int pthread_rwlockattr_destroy(pthread_rwlockattr_t *a) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'pthread_rwlock_destroy': dict(c='int pthread_rwlock_destroy(pthread_rwlock_t *rw) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'pthread_spin_destroy': dict(c='int pthread_spin_destroy(pthread_spinlock_t *s) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'sem_destroy': dict(c='int sem_destroy(sem_t *sem) { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'pthread_getconcurrency': dict(c='int pthread_getconcurrency() { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 'pthread_mutex_getprioceiling': dict(c='int pthread_mutex_getprioceiling(const pthread_mutex_t *restrict m, int *restrict ceiling) { return EINVAL; }', x0='22', mem='mem', io='returns 22; memory unchanged'),
 'pthread_mutex_setprioceiling': dict(c='int pthread_mutex_setprioceiling(pthread_mutex_t *restrict m, int ceiling, int *restrict old) { return EINVAL; }', x0='22', mem='mem', io='returns 22; memory unchanged'),
 'pthread_mutexattr_setprioceiling': dict(c='int pthread_mutexattr_setprioceiling(pthread_mutexattr_t *a, int prioceiling) { return EINVAL; }', x0='22', mem='mem', io='returns 22; memory unchanged'),
 'res_init': dict(c='int res_init() { return 0; }', x0='0', mem='mem', io='returns 0; memory unchanged'),
 '__ctype_b_loc': dict(c='const unsigned short **__ctype_b_loc(void) { static const unsigned short *const ptable = table+128; return the address of ptable; }  (static at Ghidra 0x1bfbb0)', x0='0x1bfbb0', mem='mem', io='returns 0x1bfbb0; memory unchanged'),
 '__ctype_tolower_loc': dict(c='const int32_t **__ctype_tolower_loc(void) { return the address of the static ptable; }  (static at Ghidra 0x1bfbb8)', x0='0x1bfbb8', mem='mem', io='returns 0x1bfbb8; memory unchanged'),
 '__ctype_toupper_loc': dict(c='const int32_t **__ctype_toupper_loc(void) { return the address of the static ptable; }  (static at Ghidra 0x1bfbc0)', x0='0x1bfbc0', mem='mem', io='returns 0x1bfbc0; memory unchanged'),
 '__res_state': dict(c='struct __res_state *__res_state() { static struct __res_state res; return &res; }  (res at Ghidra 0x1c0c00)', x0='0x1c0c00', mem='mem', io='returns 0x1c0c00; memory unchanged'),
 'localeconv': dict(c='struct lconv *localeconv(void) { return (the address of the static posix_lconv); }  (at Ghidra 0x1bfbe8)', x0='0x1bfbe8', mem='mem', io='returns 0x1bfbe8; memory unchanged'),
 'getpagesize': dict(c='int getpagesize(void) { return PAGE_SIZE; }  (PAGE_SIZE = libc.page_size, 32-bit field at Ghidra 0x1c22b0)', x0='mem Ⓓ[0x1c22b0]', mem='mem', io='returns mem Ⓓ[0x1c22b0]; memory unchanged'),
 'issetugid': dict(c='int issetugid(void) { return libc.secure; }  (byte at Ghidra 0x1c2282)', x0='mem Ⓑ[0x1c2282]', mem='mem', io='returns mem Ⓑ[0x1c2282]; memory unchanged'),
 'pthread_setconcurrency': dict(c="int pthread_setconcurrency(int val) { if (val < 0) return EINVAL; if (val > 0) return EAGAIN; return 0; }",
     x0="if slt 32 (a mod 2^32) 0 then 22 else if a mod 2^32 =? 0 then 0 else 11", mem="mem", io="returns EINVAL (22) for a negative 32-bit val, 0 for 0, else EAGAIN (11)"),
})

# iswcntrl: parked (ccmp flag terms; see ROADMAP)
import re as _re
def iswtab(fn, tab, extra_c, x0hi, iohi):
    ghid = tab + 0x100000
    spec = f"(mem Ⓑ[{hex(ghid)} + (mem Ⓑ[{hex(ghid)} + (a mod 2^32 >> 8)] * 32 + (a >> 3) mod 32)] >> a mod 8) .& 1"
    return dict(c=f"int {fn}(wint_t wc) {{ if (wc < 0x20000U) return (table[table[wc>>8]*32+((wc&255)>>3)]>>(wc&7))&1; {extra_c} }}  (static const unsigned char table[] at ELF {hex(tab)}, Ghidra {hex(ghid)})",
                x0=f"if a mod 2^32 <=? 131071 then {spec} else {x0hi}", mem="mem",
                io=f"for wc below 0x20000 returns bit (wc AND 7) of the bitmap byte table[table[wc>>8]*32 + ((wc AND 255)>>3)], both bytes read from memory at the table (ELF {hex(tab)}; in the loaded binary that read-only data is musl two-level bitmap); {iohi}")
T['iswpunct'] = iswtab('iswpunct', 0x73140, "return 0;", "0", "for wc >= 0x20000 returns 0")
T['iswalpha'] = iswtab('iswalpha', 0x721b0, "if (wc < 0x2fffe) return 1; return 0;", "if a mod 2^32 <=? 196605 then 1 else 0", "for 0x20000 <= wc <= 0x2fffd returns 1, otherwise 0")

T['__signbitl'] = dict(c="int __signbitl(long double x) { union ldshape u = {x}; return u.i.se >> 15; }", x0="0", mem="mem [Ⓠ 0 := 0]", io="generator skeleton only; final spec hand-edited in proofs/ (see that header)")
T['nanl'] = dict(c="long double nanl(const char *s) { return NAN; }", x0="0", mem="mem", io="generator skeleton only; final spec hand-edited in proofs/ (see that header)")
T['conjl'] = dict(c="long double complex conjl(long double complex z) { return CMPLXL(creall(z), -cimagl(z)); }", x0="0", mem="mem [Ⓠ 0 := 0]", io="generator skeleton only; final spec hand-edited in proofs/ (see that header)")

def find_ret(a, sz):
    rets = []
    for l in open('/tmp/grok_dis.txt'):
        m = _re.match(r"\s+([0-9a-f]+):\s+ret", l)
        if m:
            x = int(m.group(1), 16)
            if a <= x < a + sz: rets.append(x)
    assert len(rets) == 1, rets
    return rets[0]

TEMPLATE = open(__file__.replace('gen_leaf.py', 'leaf_template.v')).read()
outdir = sys.argv[1]
names = sys.argv[2:] or list(T)
for fn in names:
    e = T[fn]; a, sz = syms[fn]
    entry = a + 0x100000; ret = find_ret(a, sz) + 0x100000
    post = []
    if e['x0'] is not None: post.append("s R_X0 = (" + e["x0"] + ")")
    post.append("s V_MEM64 = (" + e["mem"] + ")")
    noassign_mem = e['mem'] == 'mem'
    frame_mem = ("Theorem @FN@_preserves_memory:\n  forall_endstates @FN@_armv8 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).\n"
                 "Proof. apply noassign_prog_same. prove_noassign. Qed.\n") if noassign_mem else ""
    s = TEMPLATE.replace('@FRAME_MEM@', frame_mem)
    rep = {'@FN@': fn, '@CSRC@': e['c'], '@IO@': e['io'], '@ENTRY@': hex(entry), '@ELF@': hex(a),
           '@RET@': hex(ret), '@POST@': ' /\\ '.join(post), '@EXTRA@': e.get('extra', ''),
           '@MEMNOTE@': ('Memory is unchanged' if noassign_mem else 'Memory changes exactly as stated (no other byte changes)')}
    for k, v in rep.items(): s = s.replace(k, v)
    hdr = s.split('\n *)\n', 1)[0]
    if '(*' in hdr[2:] or '*)' in hdr: sys.exit(f"{fn}: header contains a comment delimiter")
    open(f"{outdir}/{fn}_proof.v", 'w').write(s)
    print(fn, hex(entry), hex(ret))
