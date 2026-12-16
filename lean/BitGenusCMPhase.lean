module

public import BitGenusCMRankOne

@[expose] public section

/-! Unitary normalization of a theta function. A period now acts by
a sign and an alternating phase. On rational arguments this phase is
a root of unity. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

def phase (u v : V) := Complex.exp ((E u v : ℂ) * (π * Complex.I))
def half (v : V) := (2:ℂ)⁻¹ • v
def weight (v : V) := Complex.exp ((π:ℂ)/2 * inner ℂ v v)

theorem phase_formula (u v : V) :
    phase u v = Complex.exp ((π:ℂ)/2 * (inner ℂ u v - inner ℂ v u)) := by
  rw [phase,Section.symplectic]
  congr 1
  ring

theorem phase_ne (u v : V) : phase u v ≠ 0 := Complex.exp_ne_zero _
theorem weight_ne (v : V) : weight v ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight]
@[simp] theorem phase_zero (v : V) : phase 0 v = 1 := by simp [phase,E]
@[simp] theorem phase_zero' (v : V) : phase v 0 = 1 := by simp [phase,E]
@[simp] theorem phase_diag (v : V) : phase v v = 1 := by simp [phase_formula]

theorem phase_add (a b z : V) : phase (a+b) z = phase a z * phase b z := by
  simp only [phase,E,inner_add_left,Complex.add_im,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_add' (a b z : V) : phase z (a+b) = phase z a * phase z b := by
  simp only [phase,E,inner_add_right,Complex.add_im,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_swap (u v : V) : phase v u = (phase u v)⁻¹ := by
  rw [phase,skew,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
  rfl

theorem phase_neg (u v : V) : phase (-u) v = (phase u v)⁻¹ := by
  simp only [phase,E,inner_neg_left,Complex.neg_im,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

theorem phase_neg' (u v : V) : phase u (-v) = (phase u v)⁻¹ := by
  simp only [phase,E,inner_neg_right,Complex.neg_im,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

theorem phase_period {M : Type} [AddCommGroup M] (L : Periods M) (x y : M) :
    phase (L.ι x) (L.ι y) = (-1:ℂ)^(L.dual x y) := by
  rw [phase,L.integral,Complex.ofReal_intCast,Complex.exp_int_mul,Complex.exp_pi_mul_I]

theorem phase_even {M : Type} [AddCommGroup M] (L : Periods M) (x y : M) :
    phase (L.ι x) (L.ι y + L.ι y) = 1 := by
  rw [phase_add',phase_period,← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
  exact Even.neg_one_zpow ⟨_,rfl⟩

@[simp] theorem twice_half (u : V) : half u + half u = u := by
  rw [← two_smul ℂ,half,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

@[simp] theorem half_twice (u : V) : half (u+u) = u := by
  rw [half,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem half_add (u v : V) : half (u+v) = half u + half v := smul_add _ _ _
theorem half_sub (u v : V) : half (u-v) = half u - half v := smul_sub _ _ _
theorem half_neg (u : V) : half (-u) = -half u := smul_neg _ _

theorem phase_half (u v : V) : phase (half u) v = phase u (half v) := by
  rw [phase_formula,phase_formula,half,half,inner_smul_left,inner_smul_right,
    inner_smul_left,inner_smul_right,map_inv₀,map_ofNat]

theorem weight_add (z v : V) :
    weight (z+v) * phase v z = automorphy v z * weight z := by
  rw [weight,phase_formula,automorphy,weight,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [inner_add_left,inner_add_right]
  ring

namespace Periods.Section
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic} (f : L.Section ε)

def unitary (z : V) := f.val z / weight z

theorem unweight (z : V) : f.unitary z * weight z = f.val z := div_mul_cancel₀ _ (weight_ne _)

theorem unitary_period (z : V) (m : M) :
    f.unitary (z+L.ι m) = L.χ ε m * phase (L.ι m) z * f.unitary z := by
  apply mul_right_cancel₀ (weight_ne (z+L.ι m))
  rw [unweight,f.automorphic,multiplier,← f.unweight z]
  linear_combination -L.χ ε m * f.unitary z * weight_add z (L.ι m)

theorem unitary_twice (z : V) (m : M) :
    f.unitary (z+(L.ι m+L.ι m)) = phase (L.ι m+L.ι m) z * f.unitary z := by
  rw [← map_add,f.unitary_period,L.χ_twice,one_mul]

end Periods.Section
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Section.unitary_period
