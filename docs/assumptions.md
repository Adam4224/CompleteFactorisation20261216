# Assumptions and trust boundary

## Mathematical hypotheses

1. Mathlib's `RiemannHypothesis` for the Riemann zeta function.
2. [`PaperTheorem.PrimitiveDirichletGRH`](../verification/PaperTheorem.lean). For every nonzero natural modulus and every primitive nonprincipal complex Dirichlet character, every zero in the open strip $0<\Re s<1$ has real part $1/2$.

The main theorem takes both statements as hypotheses. This development imports no proof of either. Under RH the file proves equivalence with the two Dirichlet statements used internally, including nonvanishing to the right of the critical line with the principal pole excluded. It removes Euler factors for imprimitive characters and uses Mathlib's nonvanishing on and to the right of the line of real part one.

The [Dedekind zero-free input](../verification/BitArithmeticVerifiedSources.lean) is obtained from the vendored proof. There is no extra Dedekind GRH, smoothness heuristic, independence assumption about adaptively chosen relations, or assumed success rate for an arithmetic oracle. A paper citation does not supply a premise to Lean.

## Model and scope

* Inputs are canonical binary natural numbers greater than one. Expectations are over the fair product law on streams for each fixed input. There is no input distribution.
* One finite multitape controller reads fresh bits. It uses one main field plus the auxiliary fields of the pivot construction. All physical transitions up to the first halt count. Work tapes end blank and the input is restored. The output encodes prime factors with multiplicities in an order chosen by the computation.
* A nonhalting stream has infinite elapsed time. Finite extended mean and probability-one success are proved separately from real integrability. The real integral used for the asymptotic expression therefore cannot discard a positive mass of divergent runs.
* The result is an upper bound on the logarithm of the expectation. It gives neither a worst-case time bound over streams nor a specific finite threshold or lower bound. The proof makes no assertion that ordinary GNFS meets its heuristic estimate.

## Verification

The [audit](../verification/ReleaseAudit.lean) requires each of the eight [listed declarations](main-theorems.md) to be a theorem. The verification script checks the individual `#print axioms` reports and a second [traversal of bodies and types](../verification/BitReplayAxioms.lean) ignores precomputed axiom summaries. The allowed set is exactly

* `propext` — propositional extensionality
* `Classical.choice` — classical choice
* `Quot.sound` — equality of quotient classes for related representatives

An extra axiom, including `sorryAx`, fails the audit. The audit also reads the [declaration map](../paper/sections/lemma-map.tex), resolves its named declarations and checks the union of their axiom dependencies against the same allowed list. The source check also rejects placeholder tokens in the local import closure. These checks concern the named theorems and their dependencies. They make no global claim about every declaration in external libraries.

Checking relies on the pinned Lean kernel and environment, the provenance of externally installed toolchain and library artifacts, and ordinary execution of the checker and build scripts. Cached external packages can be built from pinned source instead. Checksums detect differences relative to the selected release. They do not authenticate an untrusted checkout or replace a clean build. Axiom inspection and elaboration do not verify priority claims, the prose, or the correspondence of mathematical definitions to their intended meaning. For that review see [the clause-by-clause comparison](correspondence.md).
