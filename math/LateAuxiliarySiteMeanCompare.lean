module

public import LateAuxiliaryWeightedThin

@[expose] public section

/-! Astra 6.2. A populated late auxiliary fibre pays its realized
normalizer from the same deterministic weighted reference used globally. -/
noncomputable section
namespace LateAuxiliarySiteMeanCompare
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryOuterComparison LateAuxiliaryDenominator LateAuxiliaryProjectionReference
open LateAuxiliaryWeightedThin
open AuxiliaryPrintedScales AuxiliaryTaggedPopulation
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open scoped Topology Classical BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

theorem meanUpper {j : ℕ} {r : Row} {N q p : ℕ} (kind : q=1 ∨ q.Prime)
    (Mp : 0<fieldHeight j N) (Bpos : 0<(keptDen (widthAt j r N) q p).card)
    (ask : Request (exponent j r N)) :
    weightedReference q p ask≤2*reference j r N q p*meanDensity q p ask := by
  let M := fieldHeight j N
  let V := widthAt j r N
  let U := tagNumerators q (baseCut j N) M V p
  let B := keptDen V q p
  let c := fun b=>denominator j r N q b ask
  have qp : 0<q := kind.elim (fun e=>e ▸ Nat.one_pos) Nat.Prime.pos
  have QR : (0:ℝ)<q := Nat.cast_pos.mpr qp
  have MR : (0:ℝ)<M := Nat.cast_pos.mpr Mp
  have bR : (0:ℝ)<B.card := Nat.cast_pos.mpr Bpos
  have two : (q:ℝ)≤2*q.totient := by
    rcases kind with e|pr
    · rw [e];norm_num
    · rw [Nat.totient_prime pr]
      exact_mod_cast (show q≤2*(q-1) by have h := pr.two_le;omega)
  change (U.card:ℝ)*(∑b∈B,c b)/((q.totient:ℝ)*(M:ℝ))≤
    2*(((U.card:ℝ)*(B.card:ℝ))/((q:ℝ)*(M:ℝ)))*((∑b∈B,c b)/(B.card:ℝ))
  have e : 2*(((U.card:ℝ)*(B.card:ℝ))/((q:ℝ)*(M:ℝ)))*((∑b∈B,c b)/(B.card:ℝ))=
      2*((U.card:ℝ)*(∑b∈B,c b)/((q:ℝ)*(M:ℝ))) := by field_simp [bR.ne',QR.ne',MR.ne'] <;> ring
  rw [e,←mul_div_assoc]
  have nn : 0≤(U.card:ℝ)*(∑b∈B,c b) :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun b _=>refNonneg ask _ _))
  have z := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ)≤2) nn) (mul_pos QR MR) (mul_le_mul_of_nonneg_right two MR.le)
  calc
    _ = (2*((U.card:ℝ)*(∑b∈B,c b)))/(2*((q.totient:ℝ)*(M:ℝ))) := by ring
    _ ≤ _ := by
      convert z using 1; ring

theorem sites (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) →
      requests j r N q p → ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      let M := fieldHeight j N
      let V := widthAt j r N
      let y := baseCut j N
      let m := reference j r N q p
      let m₀ := weightedReference q p o.ask
      ∀Q∈fieldPrimes M,∀a∈offsets M,∀s : ZMod q,∀v∈AuxiliaryTaggedPoints.points q p y M V Q a s,
      m₀≤4*capFactor*m*actualDensity q Q a o.ask v := by
  have dp := (scalePos late r).2.1
  filter_upwards [LateAuxiliaryDenominator.actual rh grh late row ω (1/2) ω0 (by norm_num),
    LateAuxiliaryDenominator.siteBounded rh late row ω ω0,requestCaps late row,
    LateAuxiliaryWeightedProjection.mLower rh late row,
    (AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_gt_atTop 0] with N sharp comp caps pop Mp
  intro q p pp cond req o M V y m m₀ Q hQ a ha s v hv
  let B := keptDen V q p
  let U := tagNumerators q y M V p
  let c := fun b=>denominator j r N q b o.ask
  let μ := meanDensity q p o.ask
  have q0 := cond.elim (fun e=>e ▸ (by decide : 0<1)) (fun h=>h.1.pos)
  have mpos : 0<m := (exp_pos _).trans_le (pop q p pp cond req)
  have Bp : 0<B.card := by
    by_contra! bad
    have z : B.card=0 := Nat.eq_zero_of_le_zero bad
    change 0<(U.card:ℝ)*(B.card:ℝ)/((q:ℝ)*(M:ℝ)) at mpos
    rw [z,Nat.cast_zero,mul_zero,zero_div] at mpos
    exact lt_irrefl _ mpos
  have BpR : 0<(B.card:ℝ) := Nat.cast_pos.mpr Bp
  let u := pointSite (j:=j) (r:=r) pp hQ ha s hv
  have co := (caps q p q0 pp req).2.1
  have qv := sharp q p q0 pp req o Q hQ a ha s v hv
  have Vp : 0<V := Nat.pow_pos (by decide)
  have per (b : ℕ) (bm : b∈B) : c b≤capFactor*c v.2 := by
    have bd : b∈childDenominators V := mem_of_mem_erase (mem_of_mem_erase bm)
    have lo : (V:ℝ)/2≤b := by
      have h := (denominatorData bd).2.1
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast (show V≤b*2 by omega)
    let t : BoxSite j r N := ⟨M*V,b,0,Nat.mul_pos Mp Vp,
      (div_le_self (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg V)) (by norm_num : (1:ℝ)≤8)).trans_eq
        (Nat.cast_mul _ _).symm,le_rfl,lo,denominatorLe bd,le_rfl,zero_le_one⟩
    exact comp q u t o q0 co
  have mean : μ≤capFactor*c v.2 := by
    have z := sum_le_sum (s:=B) per
    simp only [sum_const,nsmul_eq_mul] at z
    apply (div_le_iff₀ BpR).mpr
    exact z.trans_eq (by ring)
  have cq : c v.2≤2*actualDensity q Q a o.ask v := by
    have z := neg_le_abs (actualDensity q Q a o.ask v-c v.2)
    change |actualDensity q Q a o.ask v-c v.2|≤(1/2:ℝ)*c v.2 at qv
    linarith only [z,qv]
  have k : 0≤capFactor := (exp_pos _).le
  calc
    _ ≤ 2*m*μ := meanUpper (cond.imp_right And.left) Mp Bp o.ask
    _ ≤ 2*m*(capFactor*(2*actualDensity q Q a o.ask v)) :=
      mul_le_mul_of_nonneg_left (mean.trans (mul_le_mul_of_nonneg_left cq k)) (mul_nonneg (by norm_num) mpos.le)
    _ = _ := by ring

end LateAuxiliarySiteMeanCompare
#print axioms LateAuxiliarySiteMeanCompare.sites
