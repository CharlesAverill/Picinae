# Build all Grok Bot (agent coqettu) aarch64 musl proofs.
# Picinae is the repository's root build, reached through the symlinks in
# picinae/: run `make` at the repository root first.
# Every rocq process is memory-capped (8 GB) so a runaway tactic
# fails instead of swapping.
ROOT := ../../..
PICINAE_VO := $(patsubst picinae/%.v,picinae/%.vo,$(wildcard picinae/*.v))

all: Makefile.coq picinae-link
	bash -c 'ulimit -v 8000000; $(MAKE) -f Makefile.coq'

# Link the root build's compiled Picinae files next to the source symlinks.
picinae-link:
	@for f in picinae/*.v; do b=$$(basename $$f .v); \
	  [ -f $(ROOT)/$$b.vo ] || { echo "$(ROOT)/$$b.vo missing: run make at the repository root" >&2; exit 1; }; \
	  for ext in vo vos vok glob; do [ -e $(ROOT)/$$b.$$ext ] && ln -sf ../$(ROOT)/$$b.$$ext picinae/$$b.$$ext; done; true; \
	done

Makefile.coq: _CoqProject
	rocq makefile -f _CoqProject -o Makefile.coq

# Print the axioms every main theorem depends on (must be none beyond
# Picinae's own).
assumptions: Makefile.coq picinae-link
	touch proofs/Assumptions.v
	bash -c 'ulimit -v 8000000; $(MAKE) -f Makefile.coq'

clean: Makefile.coq
	$(MAKE) -f Makefile.coq clean
	rm -f Makefile.coq Makefile.coq.conf
	rm -f picinae/*.vo picinae/*.vos picinae/*.vok picinae/*.glob

.PHONY: all clean assumptions picinae-link
