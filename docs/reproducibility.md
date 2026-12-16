# Reproducing the result

## Fresh checkout

Use the exact published Git commit. Record `git rev-parse HEAD` and check that `git status --porcelain` is empty. Use a fresh checkout for a clean replay. Avoid paths with long prefixes on Windows.

Install Git, Python 3.11 or newer and Elan. Make sure the project's Lean and Lake commands use the checked-in [toolchain](../lean-toolchain). The Python scripts use the standard library. On a Linux host with working user namespaces and bubblewrap, run these commands from the root.

```sh
elan toolchain install leanprover/lean4:v4.36.0
lean --githash
lake exe cache get
python3 -B scripts/build
python3 -B scripts/verify
lake comparator --config comparator.json
git status --porcelain
```

The Lean commit must be `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [manifest](../lake-manifest.json) fixes Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and pins its eight transitive Git dependencies. The [vendor inventory](../vendor/README.md) documents the additional sources included in Git. Initial setup requires internet access. The official cache supplies external library artefacts. To rebuild Mathlib from its pinned sources, provision it with `lake build Mathlib` instead. A pre-existing cache is part of the trust boundary.

## What each command checks

* `lake build Solution` builds the paper proof and its Comparator entry point through the native Lake dependency graph. `lake build Challenge` separately checks the independent statement. The one deliberate placeholder warning in Challenge is expected. The two modules must never be imported together. The default `lake build` builds both targets.
* [scripts/build](../scripts/build) checks the source inventory and regenerates 26 certificate files in a temporary directory for comparison. It builds both targets and the charged-model and proof-traversal modules needed for the wider audit. Output goes under `.lake/build`. An interrupted build can resume with the same command.
* [scripts/verify](../scripts/verify) repeats the source checks, checks the compiler and dependency revisions and requires the target traces to be up to date. It runs [ReleaseAudit](../verification/ReleaseAudit.lean) afresh. Each of the [eight results](main-theorems.md) must have exactly the permitted three axioms in its individual report. A separate traversal uses imported proof bodies with private data loaded. It checks the union of dependencies of the eight theorems and the declarations named in Appendix I. Success ends with `Release verification passed.`
* [scripts/sources.py](../scripts/sources.py) reconstructs the [local graph](../verification/graph.json) and [external import list](../verification/external-imports.txt). The [SHA-256 inventory](../verification/SHA256SUMS) covers proof files, scripts, dependency configuration, Comparator entry points, metadata and the appendix declaration map. It normalises line endings and UTF-8 byte order marks. The other paper files and Git data are outside this inventory. Only regenerate it with `--write` after reviewing an intentional source revision.
* [Comparator](../comparator.json) compares the single declaration `OneNorm.completeFactorisation`. Its Linux sandbox is separate from the source and axiom checks. Run it with the pinned Lake version. If the host cannot provide bubblewrap, use a Linux host for the protected comparison. The manual [verification workflow](../.github/workflows/verify.yml) can request the pinned Palomar mechanical preflight on a public GitHub commit by selecting the applicable authorisation. This preflight does not submit the result to the registry.

## Resources

Plan for a multicore 64-bit machine, an SSD with at least 80 GB free for the compiler, packages and build outputs, and 32 GiB of RAM as a starting point. Allow an overnight run. Exporting the proof and checking it independently need additional disk, time and memory. These figures are planning estimates, not minimum specifications.

Lake schedules independent imports. The compiler thread count for individual libraries is set with `weakLeanArgs` in [lakefile.toml](../lakefile.toml). To reduce simultaneous work on a memory-constrained machine set `LEAN_NUM_THREADS` before starting Lake, for example `LEAN_NUM_THREADS=4 lake build Solution` in a POSIX shell. This is a scheduling setting, not a hard memory limit. To repeat a performance test with different weak arguments, start with fresh project outputs.

## Paper

See [the pdfLaTeX and BibTeX instructions](../paper/README.md) for the independent paper build. Read [the assumptions and trust boundary](assumptions.md) before interpreting any report.
