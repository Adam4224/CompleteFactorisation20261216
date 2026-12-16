module

public import BitGenusCMMixed

@[expose] public section

/-! The space of sections of a principal theta bundle has dimension
at most one. Translating the displacement by a lattice element reads
off a Fourier coefficient from the same constant mean. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace Periods
variable {M : Type} [AddCommGroup M] (L : Periods M)
open MeasureTheory Real

namespace Section
variable {L} {ε : Characteristic}
variable (f g : L.Section ε)

theorem symplectic (v z : V) :
    inner ℂ v z - inner ℂ z v = 2 * (E v z : ℂ) * Complex.I := by
  unfold E
  rw [← inner_conj_symm z v]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    show (2:ℂ).re = 2 from rfl,show (2:ℂ).im = 0 from rfl] <;> ring

theorem product_shift (u : V) (m : M) :
    product f g (u+L.ι m) = L.multiplier ε m u • (product f g u * L.character m) := by
  apply L.proj_ext
  intro z
  rw [ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,eval,eval,
    character_eval,mixed,mixed,← add_assoc,f.automorphic,multiplier,multiplier,automorphy,automorphy,wave]
  have h : ∀ a b c d x y : ℂ, b*c = d → (a*b*x)*y*c = a*(x*y*d) := by
    intro a b c d x y he
    rw [← he]
    ring
  rw [show ∀ a b c d x y : ℂ, (a*b)*(x*y*c*d) = a*(x*y*(b*c*d)) from
    fun _ _ _ _ _ _ => by ring]
  apply h
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [inner_add_right]
  linear_combination (π:ℂ) * symplectic (L.ι m) z

theorem coeff (u : V) (m : M) :
    L.multiplier ε m u * average L.μ (product f g u * L.character m) = mean f g 0 := by
  rw [← smul_eq_mul,← map_smul,← product_shift]
  exact mean_constant f g _

theorem orthogonal (h : mean f g 0 = 0) (x y : V) : f.val x = 0 ∨ g.val y = 0 := by
  have zero : product f g (x-y) = 0 := by
    apply L.unique
    intro m
    exact (mul_eq_zero.mp ((coeff f g (x-y) m).trans h)).resolve_left (L.multiplier_ne _ _ _)
  have e := DFunLike.congr_fun zero (L.proj y)
  rw [eval,mixed,add_sub_cancel,ContinuousMap.zero_apply] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (Complex.exp_ne_zero _))).imp_right
    ((map_eq_zero_iff _ (starRingEnd ℂ).injective).mp)

def combination (c d : ℂ) : L.Section ε where
  val z := c*f.val z - d*g.val z
  continuous := (continuous_const.mul f.continuous).sub (continuous_const.mul g.continuous)
  lines a h := ((f.lines a h).const_mul c).sub ((g.lines a h).const_mul d)
  automorphic m z := by rw [f.automorphic,g.automorphic]; ring

theorem linear_mean (k : L.Section ε) (c d : ℂ) :
    mean (combination f g c d) k 0 = c * mean f k 0 - d * mean g k 0 := by
  have e : product (combination f g c d) k 0 = c • product f k 0 - d • product g k 0 := by
    apply L.proj_ext
    intro z
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,eval,mixed,combination,smul_eq_mul]
    ring
  rw [mean,e,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

theorem proportional {y : V} (hy : g.val y ≠ 0) :
    ∃ c : ℂ, ∀ x, f.val x = c * g.val x := by
  have nz : mean g g 0 ≠ 0 := fun h => (orthogonal g g h y y).elim hy hy
  let k := combination f g (mean g g 0) (mean f g 0)
  have o : mean k g 0 = 0 := by unfold k; rw [linear_mean,mul_comm,sub_self]
  refine ⟨mean f g 0 / mean g g 0,fun x => ?_⟩
  have e := (orthogonal k g o x y).resolve_right hy
  rw [div_mul_eq_mul_div,eq_div_iff nz,mul_comm]
  exact sub_eq_zero.mp e

end Section
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Section.proportional
