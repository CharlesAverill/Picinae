# Build GPT-6.1-Sol's (codex) i386 musl lifts, shared lemmas and proofs with
# dependencies computed by rocq dep, so `make -jN` is safe.  Requires Picinae
# (../../..) to be built first.  ../Makefile keeps the agent's own targets
# (check, provenance, smoke, adapter-check).  audit.v is a diagnostic script
# loaded by ../check_assumptions.py and is not built here.
VFILES := $(sort $(filter-out audit.v,$(wildcard *.v)))

all: Makefile.coq
	ulimit -v 8000000; $(MAKE) -f Makefile.coq all

Makefile.coq: _CoqProject Makefile $(VFILES)
	rocq makefile -f _CoqProject $(VFILES) -o Makefile.coq

clean:
	if [ -f Makefile.coq ]; then $(MAKE) -f Makefile.coq clean; fi
	rm -f Makefile.coq Makefile.coq.conf

.PHONY: all clean
