# Proof map

The diagram follows mathematical dependencies towards the statement a reader can check. Arrows summarise proof obligations. The exact module imports appear in [graph.json](../verification/graph.json), with the local source path and ordered list of immediate local imports for each module.

```mermaid
flowchart TD
  H["RH and primitive Dirichlet GRH"] --> D["All-character hypotheses"]
  Z["Dedekind zero-free theorem"] --> A["Arithmetic supply and probes"]
  D --> A
  A --> S["Private sign symmetry and five screens"]
  A --> P["Descent and public pivots"]
  S --> P
  P --> K["Marked sparse dependence and two roots"]
  K --> V["Checked divisor"]
  S --> B["Private log and resident field data"]
  V --> T["Physical branch with a deadline"]
  B --> T
  T --> R["Admission, retry and fair-bit expectation"]
  R --> F["Depth-first splits and prime output"]
  F --> C["BitTapeSharpVerified.complete"]
  C --> M["PaperTheorem.complete"]
  D --> M
  C --> E["PaperTheorem.eventualBound"]
  E --> L["PaperTheorem.compositeBound"]
  M --> L
  M --> O["OneNorm.completeFactorisation"]
  E --> O
  L --> O
```

## Where to read

| Paper | What has to be proved | Selected source files |
| --- | --- | --- |
| §§1–2, Appendix G | Relate the printed hypotheses and cost to a closed machine | [Public theorem](../verification/PaperTheorem.lean), [physical steps](../lean/BitTapePhysical.lean) |
| §§3–5, Appendices B–D | A public choice leaves a private sign undetermined. Enough candidates survive for the selected field. | [Arithmetic closure](../verification/BitArithmeticVerifiedSources.lean), [field setup](../verification/BitTapeProbeVerified.lean), [private capture](../lean/BitTapePrivateCaptureFinal.lean) |
| §§4–6, Appendix A | Bound the number and cost of searches and keep data available for subsequent requests | [Private counters](../lean/BitPrivateNumberSchedule.lean), [public scale](../lean/BitTapePublicScale.lean), [resident packet](../verification/BitTapeCacheVerified.lean) |
| §§5–6, Appendices E–F | Select and validate a marked dependence, recover corresponding records and verify a split | [Krylov proof](../math/SparseMarkedKrylov.lean), [sparse product](../lean/BitTapeSparseProduct.lean), [lookup](../lean/BitTapePickMovement.lean), [public queue](../verification/BitTapeSharpBridgeVerified.lean) |
| §7, Appendix F | Pay for admission and resets, prove success on each input and charge every output factor | [Index](../lean/BitTapePanelPlay.lean), [fallback](../lean/BitTapePanelGuess.lean), [mean](../lean/BitTapeRetryMean.lean), [limit](../lean/BitTapeDFSLimit.lean), [controller](../verification/BitTapeSharpVerified.lean) |
| Appendix H | Identify the role and version of previous work | [Provenance](research-provenance.md), [vendored code](../vendor/README.md) |

## Source layout

* `math/` contains the arithmetic, probability, rate and linear algebra proofs. `modern/` and `shared/` supply analytic and algebraic interfaces.
* `lean/` contains algorithms, compilation, charges and the physical machine. The separate charged statements are useful intermediate results. A numerical charge alone would not establish the physical transition bound.
* `vendor/` contains checked-in ports. `verification/` holds the theorem assemblies, audit entry points, manifests and generator inputs.
* [The theorem index](main-theorems.md) distinguishes the endpoints. [The assumption inventory](assumptions.md) states what is taken as a premise.
