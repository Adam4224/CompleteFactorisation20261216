module

public import MainRoutedEarlyNormalization
public import Mathlib.Data.Nat.Size
public import MainOuterReferences
public import AuxiliaryEnvelopeAtPoint

@[expose] public section

/-! Astra 6.2. Comparison of the actual early-source scalar references
with the deterministic scale in the complete-octave normalization. -/
noncomputable section
namespace MainRoutedEarlyPointPrices

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open MainRoutedEarlyNormalization
open FifthHighBoxes (nextBits)
open AuxiliaryOuterReferences (Site)
open scoped Classical Topology

set_option maxRecDepth 12000
set_option maxHeartbeats 4800000

def pointDensity (N : ℕ) (j : Fin 5) (q Q r : ℕ) (v : ℕ×ℕ) : ℝ :=
  PhysicalPointTest.ref (.ordinary (e:=nextBits N (levelBits N (route j))))
    ⌊FifthChildPairAtSearch.radius N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs

theorem compare (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s q : ℕ) [NeZero q],
    j.val<3 → Bands N j s → 0<q → q≤childCeiling N j →
    ∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),∀ (t : ZMod q),
    ∀v∈sourcePoints q (rationalCutoff N) (fieldHeight N) (sourceWidth N j) (lowEdge s) Q r t,
      pointDensity N j q Q r v≤AuxiliaryOuterBand.factor 1*density N j q ∧
      density N j q≤AuxiliaryOuterBand.factor 1*pointDensity N j q Q r v := by
  filter_upwards [MainOuterReferences.original rh grh 1 zero_lt_one,
    OriginalMainPhysicalVolume.integerSize,MainRoutedMarked.nonzeroRoute,actualGuards,
    eventually_gt_atTop (0:ℕ)] with N comparison sizes internal guards np
  intro j s q _nz early band qp qY Q hQ r hr t v hv
  let e := levelBits N (route j)
  let V := sourceWidth N j
  let M := fieldHeight N
  let P := lowEdge s
  obtain ⟨elo,ehi,nextLe,_⟩ := internal j early
  have across : MainInternalPhysicalEndpoint.next N e (61/50)≤e := nextLe
  have qE : q≤2^e := qY.trans (Nat.pow_le_pow_right (by decide) nextLe)
  have g := guards j s band
  have vp : 0<V := (by decide : 0<32).trans_le g.widthLarge
  have mp : 0<M := (by decide : 0<32).trans_le g.fieldLarge
  have h0 : 0<M*V := Nat.mul_pos mp vp
  have kV : 1≤2*V^2 := by
    have z : 1≤V^2 := Nat.one_le_of_lt (pow_pos vp _)
    omega
  let scale : Site M V := {
    h := M*V
    b := V
    t := 0
    pos := h0
    low := by
      rw [Nat.cast_mul]
      exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
    high := le_rfl
    left := div_le_self (Nat.cast_nonneg _) (by norm_num)
    right := le_rfl
    t0 := le_rfl
    t1 := zero_le_one }
  have near : v∈childBox q (2*P) M V Q r t := by
    have a := @MainRoutedMarked.sourceSubset q (rationalCutoff N) M V P Q r
      g.tagAboveSmooth hQ hr t
    exact @a v hv
  have data : FifthChildAlgebra.PointData q (2*P) M V Q r t v := by
    with_reducible exact @FifthChildAlgebra.pointData q (2*P) M V Q r t hQ hr v near
  let point := AuxiliaryEnvelopeAtPoint.site data
  let mode : OriginalMainCalibration.Mode e (MainInternalPhysicalEndpoint.next N e (61/50))
      1 zero_lt_one := .ordinary
  have ok (u : Site M V) : u.h≤N :=
    (sizes e u.h 1 (61/50) elo ehi (by norm_num) (by norm_num) across
      u.pos u.high (by decide) kV).1
  have σ0 : 0<ShortScorePhysicalWidth.sigma N := by
    unfold ShortScorePhysicalWidth.sigma
    exact Nat.mul_pos (pow_pos (Nat.pow_pos (by decide)) _) (pow_pos (Nat.size_pos.mpr np) _)
  have a := comparison e q (61/50) scale point mode elo ehi (by norm_num) (by norm_num)
    across qp qE (ok scale) σ0
  have b := comparison e q (61/50) point scale mode elo ehi (by norm_num) (by norm_num)
    across qp qE (ok point) σ0
  exact ⟨a,b⟩

theorem normalizedPoint (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s q : ℕ) [NeZero q],j.val<3 → Bands N j s →
      0<q → q≤childCeiling N j →
      let P := lowEdge s
      let V := sourceWidth N j
      let M := fieldHeight N
      let y := rationalCutoff N
      ∃ hn : (sourcePrimes P).Nonempty,
        0≤capWeight N j P hn ∧
        ∀Q∈fieldPrimes M,∀r∈offsets M,∀t : ZMod q,∀v∈sourcePoints q y M V P Q r t,
          capWeight N j P hn*(sourceReference q y M V P*pointDensity N j q Q r v)≤
            AuxiliaryOuterBand.factor 1*((D N)^(130:ℝ)/(q:ℝ)) := by
  filter_upwards [compare rh grh,MainRoutedEarlyNormalization.actual rh] with N comp weights
  intro j s q nz early band qp qY P V M y
  obtain ⟨hn,a0,_,_,bound,_⟩ := weights j s q early band qp qY
  refine ⟨hn,a0,?_⟩
  intro Q hQ r hr t v hv
  have point := (comp j s q early band qp qY Q hQ r hr t v hv).1
  have m0 : 0≤sourceReference q y M V P := by
    unfold sourceReference
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc
    _ ≤ capWeight N j P hn*(sourceReference q y M V P*
          (AuxiliaryOuterBand.factor 1*density N j q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left point m0) a0
    _ = AuxiliaryOuterBand.factor 1*
          (capWeight N j P hn*(sourceReference q y M V P*density N j q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound
      ((exp_pos _).le.trans (le_max_left _ _))

#print axioms MainRoutedEarlyPointPrices.compare
#print axioms MainRoutedEarlyPointPrices.normalizedPoint
end MainRoutedEarlyPointPrices
