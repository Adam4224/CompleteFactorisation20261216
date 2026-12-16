module

public import NativeWeightedRoutedTailBound
public import MainWeightedGlobalMean

@[expose] public section

/-! Astra 6.2. Normalize the rooted denominator-weighted tail using the
actual root mass of the same bounded coefficient and rational law. -/
noncomputable section
namespace NativeWeightedRoutedRooted
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule MainRoutedRational
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming incomingData)
open OriginalMainCalibration MainInternalPhysicalEndpoint OriginalMainLocalCount
open NativeWeightedRoutedTail NativeWeightedRoutedTailBound
open scoped Classical Topology BigOperators
set_option maxHeartbeats 5900000
set_option maxRecDepth 15500

theorem normalized (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ωp : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming N,q.val≤childCeiling N j →
      ∀w : ℕ→ℝ,(∀b∈denominator (sourceWidth N j),ω≤w b ∧ |w b|≤1) →
      ∀(n : ℕ),n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
      ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let u := FifthIncomingPublic.originalSampler N large sp
      let f := fieldForm A
      let mass := @FifthIncomingPublic.markedMean u _ q.val ⟨(incomingData q).1.ne_zero⟩
        (M N) f (fun _ _ (_ : ZMod q.val) _=>1)
      @FifthIncomingPublic.markedMean u _ q.val ⟨(incomingData q).1.ne_zero⟩ (M N) f (fun Q r t _=>
        event q.val (y N) (M N) (sourceWidth N j) (lowEdge s) w Q r t)/mass≤48*(D N)^(-7*B N) := by
  filter_upwards [markedTape rh grh ω ωp,MainWeightedGlobalMean.original rh grh ω ωp,geometry]
    with N tail global geo
  intro j s band q hq w weight n deg rough A large sp u f mass
  have c := incomingData q
  letI : Fact q.val.Prime := ⟨c.1⟩
  let e := firstBits N
  have elo : baseBits N≤e := le_max_left _ _
  let o : Mode e (next N e (OriginalMainRootedResidual.printedTheta N e)) ω ωp := .ordinary
  have massLo : (1:ℝ)/8≤mass := (global n e q.val deg elo le_rfl c.1 c.2.1.le c.2.2 rough o A large sp).1
  have h := tail j s band q hq w weight large sp n f
  have mp : 0<mass := (by norm_num : (0:ℝ)<1/8).trans_le massLo
  apply (div_le_iff₀ mp).mpr
  have r0 : 0≤(D N)^(-7*B N) := rpow_nonneg (zero_le_one.trans geo.1) _
  have price := mul_le_mul_of_nonneg_right massLo (mul_nonneg (by norm_num : (0:ℝ)≤48) r0)
  exact h.trans (by nlinarith only [price])

end NativeWeightedRoutedRooted
