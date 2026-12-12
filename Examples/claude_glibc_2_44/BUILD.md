# Building the glibc 2.44 proofs

Needs Rocq 9 and `python3` (Linux or WSL).

1. Build Picinae: run `make` in the repository root.
2. From this folder, run:

   ```
   bash build.sh
   ```

It builds every `.v` file here in the right order and writes one `ok` or `FAIL` line per
file to `build.log`. A full build takes several hours, and some files need up to 13 GB of
RAM.

Options:

* `bash build.sh -n` shows the build order without building anything.
* `bash build.sh -j 3` builds up to 3 files at once (uses more RAM).
* `bash build.sh FILE.v ...` builds only those files.

All files should be `ok`. Six proofs end in `Admitted` on purpose, each with a note in the
file: `div`, `rand_r`, `isinfl`, `memset_avx2`, `pthread_mutex_lock` and `memmove_avx_nt`.
