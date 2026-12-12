# Rocq 9.1 environment for checking the proofs of the evaluation.
#
# Build from the repository root:
#   docker build -t picinae-artifact -f artifact/Dockerfile .
# Check everything (limit memory so a runaway proof is stopped, not swapped):
#   docker run --rm --memory=24g --memory-swap=24g picinae-artifact artifact/build_all.sh -j 2
# Or open a shell:
#   docker run --rm -it --memory=24g picinae-artifact
FROM ocaml/opam:ubuntu-24.04-ocaml-4.14

USER root
RUN apt-get update \
 && apt-get install -y --no-install-recommends python3 make time \
 && rm -rf /var/lib/apt/lists/*
USER opam

RUN opam update -y \
 && opam install -y rocq-core.9.1.0 rocq-stdlib.9.0.0 \
 && opam clean -a -c

WORKDIR /home/opam/picinae
COPY --chown=opam:opam . .
# Remove any build products copied from the host, so the image checks from scratch.
RUN find . \( -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.glob' \
              -o -name '*.aux' -o -name 'Makefile.coq' -o -name 'Makefile.coq.conf' \
              -o -name '.Makefile.coq.d' \) -delete

ENTRYPOINT ["opam", "exec", "--"]
CMD ["bash"]
