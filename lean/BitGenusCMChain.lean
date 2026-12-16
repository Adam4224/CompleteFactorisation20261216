module

public import BitGenusCMGrowth

@[expose] public section

/-! The domain contains elements of arbitrarily large two-power order.
Starting with two distinct unit half-periods, the Riemann identity
produces a unit at a half of their difference, up to a half-period. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 360000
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

theorem second_unit (h₁₆ : (16:κ O) ≠ 1) {w : V}
    (hw : (2:ℕ) • L.proj w = 0) (ew : N.value w = 1) :
    ∃ x, (2:ℕ) • L.proj x = 0 ∧ L.proj x ≠ L.proj w ∧ N.value x ≠ 0 := by
  obtain ⟨a,ha,hs⟩ := N.riemann h₂
  let u : Q L := ⟨w,(L.rational_iff _).mpr ⟨2,by decide,hw⟩⟩
  have e := hs (block w w 0 0) (by
    intro i
    have r : w ∈ L.rational := u.property
    fin_cases i <;> simp [block] <;> exact r)
  rw [block_pair,K_zero,ew,one_pow,mul_one,mul_one] at e
  by_contra! vanish
  have z (t : Characteristic) (ht : t ≠ 0) :
      N.value (w-half (L.ι (L.rep t))) = 0 := by
    apply vanish
    · rw [map_sub,smul_sub,hw,L.half_period,sub_zero]
    · intro h
      rw [map_sub,sub_eq_self] at h
      exact ht (L.halves_injective (h.trans (map_zero L.halves).symm))
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (by
    intro t _ ht
    rw [block_r,block_pair,K_neg,K_zero,z t ht]
    simp)] at e
  rw [block_r,block_pair,K_neg,K_zero] at e
  have av : a = 1 := by simpa [ew] using e.symm
  exact h₁₆ (ha.symm.trans (by rw [av,one_pow]))

theorem lift_unit {x w : V} (hx : x ∈ L.rational) (nx : N.value x ≠ 0)
    (hw : (2:ℕ) • L.proj w = 0) (ew : N.value w = 1) :
    ∃ y, (2:ℕ) • L.proj y = L.proj x - L.proj w ∧ N.value y ≠ 0 := by
  have r := (L.rational_iff w).mpr ⟨2,by decide,hw⟩
  have nw : N.value w ≠ 0 := by rw [ew]; exact one_ne_zero
  have nn : N.value (-w) ≠ 0 := by rw [N.value_neg]; exact nw
  obtain ⟨t,ht⟩ := N.reflect4 h₂ hx r r (L.rational.neg_mem r) nx nw nw nn
  let z : Four := ![x,w,w,-w]
  refine ⟨Riemann.r z (L.ι (L.rep t)) 0,?_,ht 0⟩
  have a : s z = half (x+w) := by simp [s,z,Fin.sum_univ_four]
  rw [Riemann.r,a,show z 0 = x by rfl,map_add,smul_add,L.half_period,add_zero,
    ← map_nsmul,two_smul,← map_sub]
  congr 1
  rw [show x - half (x + w) + (x - half (x+w)) = x+x-(half (x+w)+half (x+w)) by abel,
    twice_half]
  abel

theorem high_order (h₁₆ : (16:κ O) ≠ 1) (m : ℕ) :
    ∃ x, N.good x ∧ (2^(m+1) : ℕ) • L.proj x = 0 ∧ (2^m : ℕ) • L.proj x ≠ 0 := by
  obtain ⟨w,hw,ew⟩ := N.value_unit
  obtain ⟨x,hx,ne,nx⟩ := N.second_unit h₂ h₁₆ hw ew
  have base := N.lift_unit h₂ ((L.rational_iff _).mpr ⟨2,by decide,hx⟩) nx hw ew
  have aux (n : ℕ) : ∃ y, N.value y ≠ 0 ∧ (2^(n+2):ℕ) • L.proj y = 0 ∧
      (2^(n+1):ℕ) • L.proj y ≠ 0 := by
    induction n with
    | zero =>
      obtain ⟨y,hy,ny⟩ := base
      exact ⟨y,ny,by rw [pow_succ,mul_smul,hy,pow_one,smul_sub,hx,hw,sub_zero],
        by rw [pow_one,hy]; exact sub_ne_zero.mpr ne⟩
    | succ n ih =>
      obtain ⟨y,ny,hy,ney⟩ := ih
      obtain ⟨u,hu,nu⟩ := N.lift_unit h₂ ((L.rational_iff _).mpr ⟨_,by positivity,hy⟩) ny hw ew
      have wh (k : ℕ) : (2^(k+1):ℕ) • L.proj w = 0 := by rw [pow_succ,mul_smul,hw,smul_zero]
      exact ⟨u,nu,by rw [pow_succ,mul_smul,hu,smul_sub,hy,wh,sub_zero],
        by rw [pow_succ,mul_smul,hu,smul_sub,wh,sub_zero]; exact ney⟩
  cases m with
  | zero =>
    refine ⟨x-w,?_,by rw [pow_one,map_sub,smul_sub,hx,hw,sub_zero],
      by rw [pow_zero,one_smul,map_sub]; exact sub_ne_zero.mpr ne⟩
    exact (N.domain h₂).sub_mem (N.good_of_value ((L.rational_iff _).mpr ⟨2,by decide,hx⟩) nx)
      (N.good_of_value ((L.rational_iff _).mpr ⟨2,by decide,hw⟩) (by rw [ew]; exact one_ne_zero))
  | succ m =>
    obtain ⟨y,ny,hy,ney⟩ := aux m
    exact ⟨y,N.good_of_value ((L.rational_iff _).mpr ⟨_,by positivity,hy⟩) ny,hy,ney⟩

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.high_order
