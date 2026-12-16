# Complete Integer Factorisation at the Heuristic Number Field Sieve Constant L_N[1/3, (64/9)^(1/3)]

*An extension of KeyBreak's multilevel descent with a Lean 4 formalisation*

**[Adam Brown](https://orcid.org/0009-0000-5713-5019) · December 2026**

[Read the paper](paper/CompleteFactorisation20261216.pdf) · [pdfLaTeX source](paper/CompleteFactorisation20261216.tex) · [Lean statement](Challenge.lean) · [Proof](Solution.lean) · [How to check it](docs/reproducibility.md)

## Result

Assume the Riemann hypothesis and GRH for primitive nonprincipal Dirichlet characters. A single probabilistic multitape machine takes any binary integer $N\ge 2$ and returns its complete prime factorisation, including repeated factors. Every halt is correct. For each input it halts with probability one under independent fair bits.

Write $T_N$ for its number of physical transitions through the first halt, with infinite time on nontermination. The expected time is finite and, for every $\varepsilon>0$, all sufficiently large inputs satisfy

$$
\mathbb E[T_N]\le
\exp\!\left(\left((64/9)^{1/3}+\varepsilon\right)
(\log N)^{1/3}(\log\log N)^{2/3}\right).
$$

The coefficient matches the heuristic prediction for the general number field sieve. The proof concerns a different construction extending KeyBreak's multilevel descent. It gives no practical speedup or matching lower bound. The machine can retry forever on exceptional streams.

## The compared theorem

[OneNorm.completeFactorisation](Challenge.lean) fixes the machine, its start state and the time function before either analytic hypothesis. It takes the Riemann hypothesis for the zeta function and the assertion that every zero of each primitive nonprincipal Dirichlet L-function in the open critical strip has real part one half. Neither is proved here.

The input arrives least significant bit first. Each transition sees the control state and scanned symbols, can request a fresh bit and can write, move one cell or stay on each tape. A first halt restores the input, clears the work tapes and leaves an output that decodes to a list of primes with product $N$. This holds even on exceptional streams that terminate. There is no requirement to sort the factors.

Time includes unsuccessful attempts, resetting, recursive splits, travel and output. The time clauses fix its value on every stream. Its extended expectation is finite and its real version is integrable with mean at least one. With natural logarithms the upper limit of $\log\max(1,\mathbb E[T_N]) / ((\log N)^{1/3}(\log\log N)^{2/3})$ is at most $(64/9)^{1/3}$ over all inputs and along the composites. The explicit eventual inequality above uses one threshold per positive slack. The [Solution](Solution.lean) derives all three bounds for the concrete controller from [PaperTheorem](verification/PaperTheorem.lean).

## Sources and review

For computational number theory and algorithmic complexity, the question is whether the classical heuristic coefficient can be achieved with a proved bound that includes finding the factors and writing them out. The construction adapts KeyBreak II and III, reuses one public field and uses a shared quadratic class and one known norm in the private construction. Conditional symmetry of the private signs gives the split probability after selection. The proof carries the cost through to the physical machine. The bibliography and [research provenance](docs/research-provenance.md) distinguish these adaptations, supporting results and earlier formal work. Priority has not been established.

The mathematical construction, manuscript and Lean formalisation were produced through an AI-assisted research process. I directed the process, but I do not claim mathematical understanding of the resulting proof.

[Metadata](formalization.yaml) describes the AI contributions and review. The [statement comparison](docs/correspondence.md) records the mapping to the implementation. No independent human mathematical review is claimed. The only permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. The [assumption inventory](docs/assumptions.md) explains the proof boundary.

## Check the release

Use a fresh checkout, Python 3.11 or newer, Git and Elan. From the repository root run

```sh
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
python -B scripts/build
python -B scripts/verify
```

Lake builds the local modules and the vendored proofs. For the independent comparison on a Linux host with bubblewrap, run `lake comparator --config comparator.json`. The statement file has one intentional proof hole. The proof module must discharge the whole result without using it. See [reproducibility](docs/reproducibility.md) for the source checks, axiom audit, build requirements and cache assumptions. Run `python -B scripts/paper` to rebuild the paper with pdfLaTeX and BibTeX.

## Reading order

* [Theorem index](docs/main-theorems.md) identifies the main theorem, its corollaries and the separate charged model.
* [Correspondence audit](docs/correspondence.md) compares the paper and Lean clause by clause.
* [Assumptions](docs/assumptions.md) records the analytic hypotheses, computation model and trust boundary.
* [Proof map](docs/proof-map.md) connects the paper to the sources.
* [Research provenance](docs/research-provenance.md) identifies prior work, specific manuscript versions and formal imports.

The original code and documentation are [MIT licensed](LICENSE). The [paper and its sources](paper/LICENSE) are licensed under CC BY 4.0. [Third-party terms](vendor/README.md) include Apache-2.0 and AGPL-3.0-or-later. See [CITATION.cff](CITATION.cff) for citation metadata.
