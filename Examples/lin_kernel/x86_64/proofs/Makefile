# Build the kernel lifts (../programs) and their proofs (this directory).
# Needs Picinae (../../../..) built through Picinae_amd64.vo, and the shared x86_64
# libraries in ../../../claude_glibc_2_44 (amd64_common, amd64_cstring, ...).
# Run in WSL with Rocq 9: eval "$(opam env --switch=rocq_switch)"; make -j2
VFILES := $(sort $(wildcard ../programs/lk_*_amd64.v)) $(sort $(wildcard lk_*.v))

all: Makefile.coq
	ulimit -v 8000000; $(MAKE) -f Makefile.coq all

Makefile.coq: _CoqProject Makefile $(VFILES)
	rocq makefile -f _CoqProject $(VFILES) -o Makefile.coq

clean:
	if [ -f Makefile.coq ]; then $(MAKE) -f Makefile.coq clean; fi
	rm -f Makefile.coq Makefile.coq.conf

.PHONY: all clean
