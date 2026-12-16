module

public import PrintedMainWeightedEnergy

@[expose] public section

/-! Astra 6.2. Exact change of the denominator weight units in the
main internal weighted rational reference. -/
noncomputable section
namespace PrintedMainWeightScale
open Finset Real FifthIncoming NativeWeightedPooledCentre NativeWeightedRationalPoints
open scoped Classical BigOperators

theorem scaleLower {q y M V : ℕ} (qp : 0<q) (Mp : 0<M) {ω : ℝ} (ω0 : 0≤ω)
    (w : ℕ→ℝ) (bound : ∀b∈childDenominatorsAt q V,ω≤w b) :
    ω*childReference q y M V≤scale q M (childNumerators q y M V) (childDenominatorsAt q V) w := by
  let U:=childNumerators q y M V
  let B:=childDenominatorsAt q V
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qT : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp)
  have MR : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have sumW : (B.card:ℝ)*ω≤∑b∈B,w b := by
    calc
      _ = ∑_b∈B,ω := by simp
      _ ≤ _ := sum_le_sum bound
  have a : (U.card:ℝ)/(q:ℝ)≤(U.card:ℝ)/q.totient :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) qT (Nat.cast_le.mpr (Nat.totient_le q))
  calc
    _ = (((B.card:ℝ)*ω)*((U.card:ℝ)/q))/(M:ℝ) := by unfold childReference;dsimp only [B,U];ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul sumW a (div_nonneg (Nat.cast_nonneg _) qR.le)
      ((mul_nonneg (Nat.cast_nonneg B.card) ω0).trans sumW)) MR.le

theorem determinantScale (q M : ℕ) (U B : Finset ℕ) (w : ℕ→ℝ) (d : ℝ) (dn : d≠0) :
    scale q M U B w=d*scale q M U B (fun b=>w b/d) := by
  unfold scale
  rw [←Finset.sum_div]
  calc
    _ = (d*d⁻¹)*((∑ b∈B,w b)*((U.card:ℝ)/q.totient)/M) := by
      rw [show d*d⁻¹=1 by field_simp [dn],one_mul]
    _ = _ := by ring

theorem countScale (A : Finset (ℕ×ℕ)) (w : ℕ→ℝ) (d : ℝ) (dn : d≠0) :
    weighted A w=d*weighted A (fun b=>w b/d) := by
  unfold weighted
  rw [←Finset.sum_div,mul_div_cancel₀ _ dn]

end PrintedMainWeightScale
#print axioms PrintedMainWeightScale.determinantScale
