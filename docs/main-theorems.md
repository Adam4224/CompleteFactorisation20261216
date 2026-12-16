# Theorem index

The [Comparator statement](../Challenge.lean) and [Solution](../Solution.lean) compare `OneNorm.completeFactorisation`. It binds the machine, initial control and elapsed time before both analytic hypotheses. The proof supplies the concrete controller and combines the three conclusions below.

The paper’s Theorem 1.1 is expressed by [`PaperTheorem.complete`](../verification/PaperTheorem.lean), together with the explicit eventual and composite conclusions below. Start at the definitions of `PrimitiveDirichletGRH`, `controller`, `start`, `FirstHalt`, `Answer`, `time`, `expectedTime` and `scale` in that file. The theorem applies to the named closed controller. It directly supplies a witness for the existential formulation in the paper.

| Theorem | What to inspect |
| --- | --- |
| [`OneNorm.completeFactorisation`](../Solution.lean) | The single Comparator target covering all of Theorem 1.1. |
| [`PaperTheorem.complete`](../verification/PaperTheorem.lean) | Finiteness of the tape index, cell alphabet with blank and control. For each input above one, first-halt correctness on every stream, probability-one success, measurable time, finite mean at least one and the upper limsup over all inputs. |
| [`PaperTheorem.eventualBound`](../verification/PaperTheorem.lean) | For every positive slack, one threshold works for every larger input on the same machine. This rules out reliance on a default real limsup for unbounded values. |
| [`PaperTheorem.compositeBound`](../verification/PaperTheorem.lean) | The same upper coefficient on the cofinal filter of composites. The file proves that this filter is nontrivial. |
| [`PaperTheorem.dirichletAssumptions_iff`](../verification/PaperTheorem.lean) | Equivalence of the primitive and internal Dirichlet hypotheses assuming RH. |
| [`BitTapeSharpVerified.complete`](../verification/BitTapeSharpVerified.lean) | The assembled physical controller and its certificate under the internal hypotheses. |
| [`BitZFactoringVerified.complete`](../verification/BitZFactoringVerified.lean) | The separate charged bit model with finite random words and invariance under extra padding. |
| [`BitZFairVerified.complete`](../verification/BitZFairVerified.lean) | That charged model with independent fair bits and an integral of the charge. |

The charged statements have their own termination and accounting conventions. The paper's expected time counts actual tape transitions, including setup, unsuccessful attempts, restarts, recursion and output. [Correspondence details](correspondence.md) and [assumptions](assumptions.md) explain the distinction.

The [verification entry point](../verification/ReleaseAudit.lean) checks all eight declarations. The proof and verification scripts do not run a practical factorisation program.
