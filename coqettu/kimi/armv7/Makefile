# Build Kimi's ARMv7 musl lifts, shared lemmas and proofs.
# Requires Picinae (../../..) to be built first.  Dependency order comes from
# rocq dep, so `make -jN` is safe.  Each rocq process is capped at 8 GB.
VFILES := $(sort $(wildcard *.v))

all: Makefile.coq
	ulimit -v 8000000; $(MAKE) -f Makefile.coq all

Makefile.coq: _CoqProject Makefile $(VFILES)
	rocq makefile -f _CoqProject $(VFILES) -o Makefile.coq

clean:
	if [ -f Makefile.coq ]; then $(MAKE) -f Makefile.coq clean; fi
	rm -f Makefile.coq Makefile.coq.conf

.PHONY: all clean
