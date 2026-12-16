module

public import BitCMOrbit
public import BitCMSmooth

@[expose] public section

/-! Normalize the two coefficients by their weights so that at least one
of them is a unit, with no assumption on the residue characteristic. -/
noncomputable section
namespace BitCMMinimal
open BitCMOrbit BitGenusCM BitCMReduce

private theorem normalize (O : ValuationSubring ℂ) (x y : ℂ) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (ne : x ≠ 0 ∨ y ≠ 0)
    (bound : O.valuation y ^ m ≤ O.valuation x ^ n) :
    ∃ u : ℂ, u ≠ 0 ∧ O.valuation (x*u^m) = 1 ∧ O.valuation (y*u^n) ≤ 1 := by
  have xn : x ≠ 0 := by
    intro hx
    have yn := ne.resolve_left (not_ne_iff.mpr hx)
    rw [hx, map_zero, zero_pow hn.ne'] at bound
    exact pow_ne_zero m ((map_ne_zero O.valuation).mpr yn) (le_antisymm bound zero_le)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ hm
  have un : u ≠ 0 := by
    intro eq
    rw [eq,zero_pow hm.ne'] at hu
    exact inv_ne_zero xn hu.symm
  have unit : O.valuation (x*u^m) = 1 := by rw [hu,mul_inv_cancel₀ xn,map_one]
  refine ⟨u, un, unit, ?_⟩
  apply le_of_pow_le_pow_left₀ hm.ne' zero_le
  rw [one_pow, ← one_pow n, ← unit, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_pow,
    pow_right_comm (O.valuation u) n m]
  exact mul_le_mul_of_nonneg_right bound zero_le

theorem minimal (O : ValuationSubring ℂ) (L : PeriodPair) :
    ∃ (u : ℂ) (a b : κ O), u ≠ 0 ∧ Red O (A L u) a ∧ Red O (B L u) b ∧ (a ≠ 0 ∨ b ≠ 0) := by
  let x := -L.g₂/4
  let y := -L.g₃/4
  have ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! eq
    obtain ⟨hx,hy⟩ := eq
    unfold x at hx
    unfold y at hy
    apply BitCMSmooth.simple L 0
    · linear_combination 4 * hy
    · linear_combination 4 * hx
  rcases le_total (O.valuation y ^ 2) (O.valuation x ^ 3) with le | le
  · obtain ⟨u,un,unit,small⟩ := normalize O x y 2 3 (by decide) (by decide) ne le
    exact ⟨u, red O (A L u), red O (B L u), un, ⟨unit.le,rfl⟩,
      ⟨small,rfl⟩, Or.inl (red_ne unit)⟩
  · obtain ⟨u,un,unit,small⟩ := normalize O y x 3 2 (by decide) (by decide) ne.symm le
    exact ⟨u, red O (A L u), red O (B L u), un, ⟨small,rfl⟩,
      ⟨unit.le,rfl⟩, Or.inr (red_ne unit)⟩

end BitCMMinimal

set_option linter.hashCommand false in
#print axioms BitCMMinimal.minimal
