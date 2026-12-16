module

public import ProbeTowerWeight
import all ProbeExactLOTransfer

@[expose] public section

/-! Astra 6.2. The actual printed population of an initialized proposal
and the Kummer field attached to a kept square class. -/

set_option linter.hashCommand false
set_option maxHeartbeats 3200000
set_option maxRecDepth 17000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace ProbeTowerNative
open NativeInitializedField NativeProbeParameters NativeProbeKummer PublicFieldSquares
open Finset Polynomial ProbePrintedWindow ProbeCanonicalPopulation ProbeActualPrimeSums ProbeExactLOTransfer
open scoped NumberField Classical BigOperators
open private view_base view_inert from ProbeExactLOTransfer

variable {N n : ℕ} (P : Proposal N n)

theorem printed_populations (w : ℕ) (u : P.Kˣ) [Fact (Irreducible (quadratic u))]
    (non : (QuotientGroup.mk u : SquareClass P.K) ≠ 1)
    (keepClass : (QuotientGroup.mk u : SquareClass P.K) ∈ Kept P) :
    let x := xNat (NativeProbeParameters.precision P w)
    (∑ Q ∈ primeIdeals (Extension u) x, Real.log (idealNorm Q.val)) =
      2 * ((∑ Q ∈ primeIdeals P.K x, Real.log (idealNorm Q.val)) -
        ∑ Q ∈ inertPrimes P.K (Extension u) x, Real.log (idealNorm Q.val)) := by
  have pg := precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)
  exact ProbeTowerWeight.printed_log_weight pg.1 (Dpos P) pg.2.2.2.2.2.1
    (NativeProbeKummer.degree u) u (root u) (root_sq u) (generator u) (supports P keepClass) non

theorem printed_degree_one (w : ℕ) (u : P.Kˣ) [Fact (Irreducible (quadratic u))]
    (non : (QuotientGroup.mk u : SquareClass P.K) ≠ 1)
    (keepClass : (QuotientGroup.mk u : SquareClass P.K) ∈ Kept P) :
    let x := xNat (NativeProbeParameters.precision P w)
    degreeOne (K:=Extension u) x baseTerm =
      2 * (degreeOne (K:=P.K) x baseTerm - degreeOne (K:=P.K) x (inertTerm (Extension u))) := by
  dsimp only
  rw [view_base, view_base, view_inert]
  exact printed_populations P w u non keepClass

end ProbeTowerNative

#print axioms ProbeTowerNative.printed_degree_one
