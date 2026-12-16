module

public import BitGenusCMSurfaceGroup

@[expose] public section

/-! A point in the projective kernel acts on the coordinates by a constant times a character. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

namespace Normalized
variable (N : L.Normalized O)



open Projective
variable {N}
namespace Frame
variable (T : N.Frame)

theorem equivalent (x y : Q L) : T.uniformize x = T.uniformize y ↔
    ∃ a : κ O, a ≠ 0 ∧ N.coord x = a • N.coord y := by
  change point (Cone.coord N.coord x) (N.coord_ne T x) = point (Cone.coord N.coord y) (N.coord_ne T y) ↔ _
  constructor
  · intro h
    have e : Projective.norm (N.coord x) = Projective.norm (N.coord y) := congrArg Point.val h
    obtain ⟨a,ha,hx⟩ := norm_spec (N.coord x)
    obtain ⟨b,hb,hy⟩ := norm_spec (N.coord y)
    rw [hx,hy] at e
    exact ⟨_,mul_ne_zero (inv_ne_zero ha) hb,by rw [mul_smul,← e,inv_smul_smul₀ ha]⟩
  · rintro ⟨a,ha,e⟩
    apply Point.ext
    change Projective.norm (N.coord x) = Projective.norm (N.coord y)
    rw [e,norm_smul ha]

theorem multiplier {z : Q L} (hz : T.uniformize z = 0) :
    ∃ (a : κ O) (c : Q L → κ O), a ≠ 0 ∧ (∀ x, c x ≠ 0) ∧
      (∀ x y, c (x+y) = c x * c y) ∧ (∀ x, N.coord (x+z) = (a*c x) • N.coord x) := by
  choose f hf e using fun x : Q L => (T.equivalent (x+z) x).mp (by rw [map_add,hz,add_zero])
  have square (x y : Q L) : f (x+y) * f (x-y) = f x ^ 2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (N.coord_ne T (x+y))
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (N.coord_ne T (x-y))
    have q := T.form_eval (x+z) y i j
    rw [add_right_comm x z,show x+z-y = x-y+z by abel,e,e,e,← one_smul (κ O) (N.coord y),
      form_scale,T.form_eval,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,one_pow,mul_one,
      mul_mul_mul_comm (f (x+y))] at q
    exact mul_right_cancel₀ (mul_ne_zero hi hj) q.symm
  have combo (x y : Q L) : f (x+y) * f 0 = f x * f y := by
    have a := square (mid x + mid y) (mid x - mid y)
    rw [show mid x + mid y + (mid x - mid y) = x by
      rw [add_add_sub_cancel,twice_mid],show mid x + mid y - (mid x - mid y) = y by
      rw [show mid x + mid y - (mid x - mid y) = mid y+mid y by abel,twice_mid]] at a
    have b := square (mid (x+y)) (mid (x+y))
    rw [twice_mid,sub_self,mid_add] at b
    exact b.trans a.symm
  refine ⟨f 0,fun x => f x / f 0,hf _,fun x => div_ne_zero (hf _) (hf _),fun x y => ?_,fun x => ?_⟩
  · rw [div_mul_div_comm,← combo]
    field_simp [hf]
  · rw [mul_div_cancel₀ _ (hf _),e]
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.multiplier
