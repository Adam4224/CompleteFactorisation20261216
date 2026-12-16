module

public import MainRoutedEarlyPointPrices
public import MainRoutedOwnNative
public import MainInternalQuotaDensity

@[expose] public section

/-! Astra 6.2. Compare the actual unmarked own-point density with the
normalizer used to charge complete-band marked incidences. -/
noncomputable section
namespace MainRoutedEarlyOwnReference

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open scoped Classical Topology BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem ownMembership {N P p Q r : ℕ} {j : Fin 5}
    (hp : p∈sourcePrimes P) {v : ℕ×ℕ} (hv : v∈MainRoutedRaw.rationalPoints N j p Q r) :
    v∈sourcePoints 1 (rationalCutoff N) (fieldHeight N) (sourceWidth N j) P Q r (0:ZMod 1) := by
  let M := fieldHeight N
  let V := sourceWidth N j
  let y := rationalCutoff N
  have exactSet := @FifthOwnSource.samePoints y M V p Q r (sourcePrimeData hp).1.pos
  change v∈points y M V p Q r at hv
  have own : v∈FifthSourcePairCase.ownPoints y M V p Q r := by
    rw [←exactSet]
    exact hv
  with_reducible exact @FifthSourcePairCase.ownMem y M V P p Q r hp v own

theorem densityEq (N : ℕ) (j : Fin 5) (Q r : ℕ) (v : ℕ×ℕ) :
    MainRoutedEarlyPointPrices.pointDensity N j 1 Q r v=MainRoutedOwnNative.density N j Q r v := by
  unfold MainRoutedEarlyPointPrices.pointDensity MainRoutedOwnNative.density
  simp only [PhysicalPointTest.ref,FixedContentBand.dens,PhysicalSmoothProjection.density,
    FifthChildPairAtSearch.radius,MainRoutedOwnPoint.radius,MainRoutedOwnPoint.step,
    FifthSourceUnit.step,Int.natAbs_neg,Nat.cast_one,div_one,childCeiling,levelBits]

theorem commonLower (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s p : ℕ),j.val<3 → Bands N j s → p∈sourcePrimes (lowEdge s) →
      ∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),
      ∀v∈MainRoutedRaw.rationalPoints N j p Q r,
      MainRoutedEarlyNormalization.density N j 1≤AuxiliaryOuterBand.factor 1*MainRoutedOwnNative.density N j Q r v := by
  filter_upwards [MainRoutedEarlyPointPrices.compare rh grh] with N price
  intro j s p early band hp Q hQ r hr v hv
  have own := @ownMembership N (lowEdge s) p Q r j hp v hv
  have z := price j s 1 early band (by decide) (Nat.one_le_of_lt (Nat.pow_pos (by decide)))
    Q hQ r hr 0 v own
  rw [←densityEq]
  exact z.2

theorem sharpOwnPoint (rh : RiemannHypothesis) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p Q r : ℕ),j.val<3 → p.Prime →
      Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
      ∀v∈MainRoutedRaw.rationalPoints N j p Q r,
      exp (-((5063/15000+η)*H N))≤MainRoutedOwnNative.density N j Q r v := by
  filter_upwards [MainInternalQuotaDensity.density rh η ηp,MainInternalQuotaEndpoint.outer,
    MainInternalPhysicalEndpoint.retained rh 0 le_rfl,MainInternalPhysicalEndpoint.cutBounds,
    MainRoutedMarked.nonzeroRoute,FifthNumericalDebit.bitsTop.eventually_ge_atTop 64,
    timeTop.eventually_ge_atTop 100] with N sharp outer physical cut routed top hN
  intro j p Q r early pp hQ hr v hv
  obtain ⟨lo,hi,next,_⟩ := routed j early
  let e := levelBits N (route j)
  let k := MainInternalPhysicalEndpoint.next N e (61/50)
  let Y := MainInternalPhysicalEndpoint.logCut N e (61/50)
  let h := MainRoutedOwnPoint.step Q r v
  let t := (v.1:ℝ)/v.2
  let X := MainRoutedOwnPoint.radius N Q r v
  let x := ⌊X⌋₊
  let u := log (x:ℝ)/Y
  obtain ⟨bpos,_,_,strip,bcap,t0,t1,hpos,hcap,_⟩ := MainRoutedOwnNative.geometryAt pp hQ hr hv
  have θ0 : (0:ℝ)<61/50 := by norm_num
  have θmax : (61/50:ℝ)≤69/20 := by norm_num
  have one : (1:ℕ)≤2^e := Nat.one_le_of_lt (Nat.pow_pos (by decide))
  have dim := physical e 1 h v.2 (61/50) t X lo hi θ0 θmax next Nat.one_pos one hpos hcap
    strip bcap t0 (t1.trans (by norm_num))
  have xp : 0≤X := by dsimp only [X,MainRoutedOwnPoint.radius,ShortScorePhysicalWidth.outer]; positivity
  have near : X/(2*(((2^k:ℕ):ℝ)^(0:ℝ)))≤X := by rw [rpow_zero,mul_one]; exact div_le_self xp (by norm_num)
  obtain ⟨x13,ul,uh,_⟩ := dim near le_rfl
  have x0 : 0<x := (by decide : 0<13).trans_le x13
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr x0
  have cuts := cut e (61/50) θ0 next hi
  have Yp : 0<Y := by dsimp only [Y]; linarith only [cuts.1,hN]
  have sharpX := outer e 1 h v.2 (61/50) t hi θ0 next Nat.one_pos hpos hcap bpos bcap t0
    (t1.trans (by norm_num))
  have index : u≤(mainDegree N:ℝ)*(61/50) := (div_le_iff₀ Yp).mpr (
    (log_le_log xr (Nat.floor_le xp)).trans (sharpX.trans_eq (by dsimp only [Y];ring)))
  have id : (x:ℝ)=exp (u*Y) := by dsimp only [u]; rw [div_mul_cancel₀ _ Yp.ne',exp_log xr]
  have k64 : 64≤k := top.trans (le_max_left _ _)
  have hit := sharp k x u k64 x0 (by linarith only [ul]) uh cuts.1 cuts.2.1 id
    (61/50) θ0.le (by norm_num) index
  rw [show (83/100:ℝ)*(61/50)/3=5063/15000 by norm_num] at hit
  change _≤SmoothRatios.Ψ (2^k) x/x
  simpa only [neg_mul] using hit

#print axioms MainRoutedEarlyOwnReference.ownMembership
#print axioms MainRoutedEarlyOwnReference.commonLower
#print axioms MainRoutedEarlyOwnReference.sharpOwnPoint
end MainRoutedEarlyOwnReference
