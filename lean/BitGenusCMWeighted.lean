module

public import BitGenusCMReflection

@[expose] public section

/-! The reflected theta sum becomes holomorphic after restoring the
four Gaussian factors. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

namespace Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic} (f : L.Section ε)

def W (z : Four) := ∏ i, weight (z i)

theorem W_ne (z : Four) : W z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => weight_ne _

theorem W_eq (z : Four) :
    W z = Complex.exp ((π:ℂ)/2 * ∑ i, inner ℂ (z i) (z i)) := by
  rw [Finset.mul_sum,Complex.exp_sum]
  rfl

theorem norm_r (z : Four) (t : V) :
    ∑ i, inner ℂ (r z t i) (r z t i) = (∑ i, inner ℂ (z i) (z i)) -
      inner ℂ t (s z) - inner ℂ (s z) t + inner ℂ t t := by
  let u := -s z + half t
  have e (i) : r z t i = z i + u := by unfold r u; abel
  simp only [e,inner_add_left,inner_add_right,Finset.sum_add_distrib,← sum_inner _ z u,← inner_sum _ z u,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [sum_eq z]
  simp only [u,half,inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,
    inner_smul_left,inner_smul_right,map_inv₀,map_ofNat,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem W_r (z : Four) (t : V) :
    W z * phase t (s z) = kernel t (s z) * W (r z t) := by
  rw [W_eq,phase_formula,kernel,W_eq,norm_r,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem weighted (z : Four) :
    W z * G f z = ∑ t, kernel (L.ι (L.rep t)) (s z) *
      ∏ i, f.val (r z (L.ι (L.rep t)) i) := by
  rw [G,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [T,← mul_assoc,W_r,mul_assoc,W,P,← Finset.prod_mul_distrib]
  simp only [mul_comm (weight _),f.unweight]

theorem W_single (z : Four) (j : Fin 4) (v : V) :
    W (z + Pi.single j v) * weight (z j) = W z * weight (z j+v) := by
  have h (i : Fin 4) : weight (z i + (Pi.single j v : Four) i) =
      weight (z i) * if i = j then weight (z j+v) / weight (z j) else 1 := by
    by_cases e : i = j
    · subst i
      simp [mul_div_cancel₀ _ (weight_ne _)]
    · simp [e]
  simp only [W,Pi.add_apply,h,Finset.prod_mul_distrib]
  simp [mul_assoc,weight_ne]

theorem G_weighted (z : Four) (j : Fin 4) (m : M) :
    W (z + Pi.single j (L.ι m)) * G f (z + Pi.single j (L.ι m)) =
      L.multiplier ε m (z j) * (W z * G f z) := by
  rw [G_single,multiplier]
  apply mul_right_cancel₀ (weight_ne (z j))
  linear_combination L.χ ε m * phase (L.ι m) (z j) * G f z * W_single z j (L.ι m) +
    L.χ ε m * W z * G f z * weight_add (z j) (L.ι m)

theorem G_continuous : Continuous (fun z => W z * G f z) := by
  simp_rw [weighted]
  have := f.continuous
  unfold kernel r s half
  fun_prop

theorem G_line (g : ℂ → Four) (hg : ∀ i, Differentiable ℂ (fun v => g v i)) :
    Differentiable ℂ (fun v => W (g v) * G f (g v)) := by
  have hs : Differentiable ℂ (fun v => s (g v)) :=
    (Differentiable.fun_sum (u := Finset.univ) (A := fun i v => g v i) (fun i _ => hg i)).const_smul ((2:ℂ)⁻¹)
  simp_rw [weighted]
  apply Differentiable.fun_sum
  intro t _
  let u := L.ι (L.rep t)
  have h := (innerSL ℂ u).differentiable.comp hs
  apply Differentiable.mul (((h.sub_const (inner ℂ u u / 2)).const_mul (π:ℂ)).cexp)
  apply Differentiable.fun_finsetProd
  intro i _
  exact f.lines _ (((hg i).sub hs).add_const _)

end Riemann
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Riemann.G_line
