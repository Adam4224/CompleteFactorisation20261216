module

public import BitGenusCMRegularLocus

@[expose] public section

/-! The subgroup found by testing half-periods is exactly the locus where
the Kummer map has a projective value. Its coordinates span the full
four-dimensional space even on this subgroup. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)

variable (h₂ : O.valuation 2 = 1)
include h₂

theorem pair_ne (x : Q L) : N.pair x ≠ 0 ↔ N.good x.val := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := Function.ne_iff.mp h
    change N.K x.val y.val ≠ 0 at hy
    rw [K,mul_ne_zero_iff] at hy
    have e := N.good_midpoint h₂ (L.rational.add_mem x.property y.property)
      (L.rational.sub_mem x.property y.property) hy.1 hy.2
    rwa [show x.val + y.val + (x.val - y.val) = x.val+x.val by abel,half_twice] at e
  · rintro ⟨_,m,hm⟩ zero
    have e : N.K x.val (half (L.ι m)) = 0 := congrFun zero (L.hpoint m)
    have h := (mul_eq_zero.mp e).resolve_left hm
    apply hm
    apply (N.zero_congr h₂ (L.rational.add_mem x.property (L.rational_half (L.rational_period m))) _).mpr h
    rw [← sub_eq_zero,← map_sub,
      show x.val + half (L.ι m) - (x.val - half (L.ι m)) = half (L.ι m) + half (L.ι m) by abel,
      twice_half,proj_period]

theorem span_good :
    Submodule.span (κ O) (N.pair '' {x : Q L | N.good x.val}) = N.space := by
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_subset_range _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    by_cases h : N.pair x = 0
    · rw [h]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨x,(N.pair_ne h₂ x).mp h,rfl⟩

theorem pair_period (x : Q L) (m : M) :
    N.pair (x + ⟨L.ι m,L.rational_period _⟩) =
      (red O (phase (L.ι m) x.val))^2 • N.pair x := by
  funext y
  change N.K (x.val + L.ι m) y.val = _ * N.K x.val y.val
  have h : red O (L.χ N.char m) ^ 2 = 1 := by
    have s := L.χ_sq N.char m
    have v := val_root O (show ∃ n : ℕ, n ≠ 0 ∧ L.χ N.char m ^ n = 1 from ⟨2,by decide,by rw [sq,s]⟩)
    rw [sq,← red_mul v.le v.le,s,red_one]
  rw [K,K,add_right_comm x.val,add_sub_right_comm,
    N.value_period h₂ (L.rational.add_mem x.property y.property) m,
    N.value_period h₂ (L.rational.sub_mem x.property y.property) m]
  have r : red O (phase (L.ι m) (x.val + y.val)) * red O (phase (L.ι m) (x.val-y.val)) =
      red O (phase (L.ι m) x.val) ^ 2 := by
    rw [← red_mul (val_phase O (L.rational_period m) (L.rational.add_mem x.property y.property)).le
      (val_phase O (L.rational_period m) (L.rational.sub_mem x.property y.property)).le,
      ← phase_add',show x.val+y.val+(x.val-y.val) = x.val+x.val by abel,phase_add',
      red_mul (val_phase O (L.rational_period m) x.property).le
        (val_phase O (L.rational_period m) x.property).le,sq]
  linear_combination N.value (x.val + y.val) * N.value (x.val-y.val) *
    (red O (L.χ N.char m) ^ 2 * r + (red O (phase (L.ι m) x.val))^2 * h)

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.pair_ne
