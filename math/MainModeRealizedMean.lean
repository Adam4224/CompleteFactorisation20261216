module

public import OriginalMainWeightedPointLower

@[expose] public section

/-! Astra 6.2. True root-conditional mean of every internal main test. -/
noncomputable section
namespace MainModeRealizedMean
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainOrdinaryWindows OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open OriginalMainLocalCount OriginalSignedRootTape FifthChildAlgebra OriginalMainScalarObservation
open GaussianContent ScalarConditioned GaussianFibres
open scoped Topology Classical BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := OriginalMainRootedResidual.printedTheta N e
    ∀o : OriginalMainCalibration.Mode e (next N e θ) ω ω0,∀A : BaseFamily N n, ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
    let P := childBox q (y N) (M N) (internalWidth N e) Q r s
    let f := fieldForm A Q r
    let σ := ShortScorePhysicalWidth.sigma N
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    OriginalMainScalarObservation.scalarConstant (1/512)*(∑v∈P,OriginalMainLocalCount.density N q Q r o.ask v)≤
      finiteMean N.size σ E (fun x=>∑v∈P,(PhysicalPointTest.test o.ask).read (FifthChildPointCase.value q Q r f v x)) := by
  filter_upwards [OriginalMainWeightedPointLower.originalAt rh grh ω ω0] with N per
  intro n e q deg elo ehi pr ql qu rough θ o A Q hQ r hr s hs P f σ E
  rw [Finset.mul_sum,OriginalUniformBandMix.rootMeanSum]
  apply Finset.sum_le_sum
  intro v hv
  change _*PhysicalPointTest.ref o.ask _ _≤_
  exact per n e q deg elo ehi pr ql qu rough o A Q hQ r hr s hs v hv

end MainModeRealizedMean
#print axioms MainModeRealizedMean.original
