module

public import BitGenusCMMaximum

@[expose] public section

/-! Integrality on every torsion group, including residue-characteristic
power torsion. We apply the addition formula to three copies of z and
one copy of -z. Three of the reflected arguments are then half-periods. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

theorem half_period (L : Periods M) (x : M) : (2:ℕ) • L.proj (half (L.ι x)) = 0 := by
  rw [← map_nsmul,two_smul,twice_half,proj_period]

def testFour (z : V) : Four := ![z,z,z,-z]

theorem s_test (z : V) : s (testFour z) = z := by
  simp [s,testFour,Fin.sum_univ_four]

namespace Normalized
variable (N : L.Normalized O)

theorem P_test (z : V) : P N.f (testFour z) = N.f.unitary z ^ 4 := by
  simp [P,testFour,Fin.prod_univ_four,N.symmetric]
  ring

theorem T_test (z : V) (m : M) :
    T N.f (testFour z) m = phase (L.ι m) z * (N.f.unitary (half (L.ι m)) ^ 3 *
      N.f.unitary (-z-z+half (L.ι m))) := by
  simp only [T,P,r,s_test,Fin.prod_univ_four]
  rw [show testFour z 0 = z by rfl,show testFour z 1 = z by rfl,
    show testFour z 2 = z by rfl,show testFour z 3 = -z by rfl,sub_self,zero_add]
  ring

theorem integral (h₂ : O.valuation 2 = 1) {w : V} (hw : w ∈ L.rational) :
    O.valuation (N.f.unitary w) ≤ 1 := by
  obtain ⟨n,hn,hnw⟩ := (L.rational_iff _).mp hw
  obtain ⟨z,hz,maximal⟩ := max_at N.f O (show 0 < n*2 by omega)
  have rat := (L.rational_iff z).mpr ⟨n*2,by omega,hz⟩
  obtain ⟨c,hc,add⟩ := addition N.f N.nonzero
  have cv : O.valuation c = 1 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ (0:ℕ))).mp
    rw [← map_pow,hc,show (16:ℂ) = 2^4 by norm_num,map_pow,h₂,one_pow,one_pow]
  have q : O.valuation (N.f.unitary z) ^ 4 ≤ O.valuation (N.f.unitary z) := by
    rw [← map_pow,← N.P_test,← one_mul (O.valuation (P _ _)),← cv,← map_mul,← add,G]
    apply O.valuation.map_sum_le
    intro t _
    rw [N.T_test,map_mul,val_phase O (L.rational_period _) rat,one_mul,map_mul,map_pow]
    have le : O.valuation (N.f.unitary (half (L.ι (L.rep t)))) ^ 3 ≤ 1 :=
      pow_le_one₀ zero_le (N.bound _ (L.half_period _))
    refine le_trans (mul_le_mul_of_nonneg_right le zero_le) ?_
    rw [one_mul]
    apply maximal
    rw [map_add,map_sub,map_neg,smul_add,smul_sub,smul_neg,hz,mul_smul,L.half_period,smul_zero]
    simp
  refine (maximal w (by rw [mul_comm,mul_smul,hnw,smul_zero])).trans ?_
  by_contra! h
  have e := pow_lt_pow_right₀ h (by decide : 1 < (4:ℕ))
  rw [pow_one] at e
  exact e.not_ge q

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.integral
