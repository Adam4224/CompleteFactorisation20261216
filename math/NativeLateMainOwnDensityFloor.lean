module

public import NativeLateMainOwnRare
public import NativeLateMainFixedCentre

@[expose] public section

/-! Astra 6.2. At a sufficiently populated fixed tag the actual
sum of scalar references controls the denominator-weighted centre. -/
noncomputable section
namespace NativeLateMainOwnDensityFloor
open Filter Real Finset IntegerInputScales FifthIncoming
open MainRoutedSchedule (Tagged)
open FifthIncomingNormalization (M)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (centre densitySum)
open NativeLateMainFixedCentre (shift)
open NativeLateMainOwnRare (rationalReference)
open scoped Classical Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 12500
set_option linter.hashCommand false

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (p : ℕ),Tagged N i p →
    let m := rationalReference k N i p
    let c := centre k N i p
    0<c ∧ ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
      m/2≤((rationalPoints k N i p Q r).card:ℝ) → c/4≤densitySum k N i p Q r := by
  filter_upwards [NativeLateMainFixedCentre.pointwise late rh,geometry] with N source geo
  intro i p tag m c
  let d := NativeLateMainDenominator.density k N i 1 (NativeLateMainSchedule.sourceWidth k N i)
  obtain ⟨m0,dL,cL,_,site⟩ := source i p tag
  have mp : 0<m := m0
  have dp : 0<d := (exp_pos _).trans_le dL
  have cp : 0<c := (half_pos (mul_pos mp dp)).trans_le cL
  refine ⟨cp,?_⟩
  intro Q hQ r hr enough
  let C := ((rationalPoints k N i p Q r).card:ℝ)
  let S := densitySum k N i p Q r
  have k0 : 0≤C/m := div_nonneg (Nat.cast_nonneg _) mp.le
  have e : 4*shift N≤1/2 := by
    unfold shift OriginalScalarScoreTypical.delta
    have h := rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)
    linarith only [h]
  have gap : |S/c-C/m|≤4*shift N*(C/m) := (site Q hQ r hr).2.2
  have bound := (abs_le.mp gap).1
  have pay := mul_le_mul_of_nonneg_right e k0
  have enough' : (1:ℝ)/2≤C/m := (le_div_iff₀ mp).mpr (enough.trans_eq' (by ring))
  have q : 1/4≤S/c := by linarith only [bound,pay,enough']
  exact (by ring : c/4=(1/4:ℝ)*c).le.trans ((le_div_iff₀ cp).mp q)

end NativeLateMainOwnDensityFloor
set_option linter.hashCommand false in
#print axioms NativeLateMainOwnDensityFloor.actual
