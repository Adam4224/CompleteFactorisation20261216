module

public import BitGenusCMCharacters

@[expose] public section

/-! A Hermitian product of sections with a variable displacement.
The weight compensates for the translation factors on both sides. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8500

namespace Periods
variable {M : Type} [AddCommGroup M] (L : Periods M)
open MeasureTheory Real

structure Section (ε : Characteristic) where
  val : V → ℂ
  continuous : Continuous val
  lines : ∀ f : ℂ → V, Differentiable ℂ f → Differentiable ℂ (fun z => val (f z))
  automorphic : ∀ a z, val (z+L.ι a) = L.multiplier ε a z * val z

def canonical (ε : Characteristic) : L.Section ε :=
  ⟨L.theta ε,L.theta_continuous ε,L.theta_line ε,L.translate ε⟩

variable {L} {ε : Characteristic}

theorem χ_conj (L : Periods M) (ε : Characteristic) (m : M) : conj (L.χ ε m) = L.χ ε m := by
  unfold χ sign
  split <;> simp

namespace Section
variable (f g : L.Section ε)

def mixed (u z : V) : ℂ := f.val (z+u) * conj (g.val z) *
  Complex.exp (-(π:ℂ) * inner ℂ z (z+u))

theorem mixed_continuous : Continuous (fun x : V × V => mixed f g x.1 x.2) := by
  have h := f.continuous
  have k := g.continuous
  unfold mixed
  fun_prop

theorem mixed_period (u z : V) (m : M) : mixed f g u (z+L.ι m) = mixed f g u z := by
  have rw1 : inner ℂ (z+L.ι m) (z+L.ι m+u) = inner ℂ z (z+u) +
      inner ℂ (L.ι m) (z+u) + inner ℂ z (L.ι m) + inner ℂ (L.ι m) (L.ι m) := by
    simp only [inner_add_left,inner_add_right]
    ring
  rw [mixed,mixed,rw1,add_right_comm z (L.ι m),f.automorphic,g.automorphic,
    multiplier,multiplier,map_mul,map_mul,L.χ_conj,automorphy,automorphy,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,map_add,map_div₀,inner_conj_symm,inner_conj_symm,map_ofNat]
  have e : ∀ (a b c x y : ℂ), (L.χ ε m*a*x)*(L.χ ε m*b*y)*c =
      x*y*(a*b*c) := by
    intro a b c x y
    linear_combination x*y*a*b*c * L.χ_sq ε m
  rw [e,← Complex.exp_add,← Complex.exp_add]
  congr 2
  ring

theorem mixed_at (u : V) : Continuous (mixed f g u) := by
  have h := f.continuous
  have k := g.continuous
  unfold mixed
  fun_prop

def product (u : V) : C(L.Torus,ℂ) :=
  L.descend (mixed f g u) (mixed_at f g u) (mixed_period f g u)

theorem eval (u z : V) : product f g u (L.proj z) = mixed f g u z :=
  L.descend_proj (mixed f g u) (mixed_at f g u) (mixed_period f g u) z

theorem swap (u : V) (x : L.Torus) :
    product g f (-u) (x + L.proj u) = conj (product f g u x) := by
  obtain ⟨z,rfl⟩ := L.proj_onto x
  rw [← map_add,eval,eval,mixed,mixed,add_neg_cancel_right,map_mul,map_mul,starRingEnd_self_apply,
    ← Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,inner_conj_symm]
  ring

theorem product_continuous : Continuous (product f g) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have op : IsOpenMap L.proj := QuotientAddGroup.isOpenMap_coe
  have sur : Function.Surjective (Prod.map (@id V) L.proj) := by
    rintro ⟨u,t⟩
    obtain ⟨v,rfl⟩ := L.proj_onto t
    exact ⟨(u,v),rfl⟩
  apply ((IsOpenMap.id.prodMap op).isQuotientMap
    (continuous_id.prodMap L.proj_continuous) sur).continuous_iff.mpr
  change Continuous (fun x : V × V => product f g x.1 (L.proj x.2))
  simp_rw [eval]
  exact mixed_continuous f g

theorem product_entire (a : ℂ → V) (ha : Differentiable ℂ a) (x : L.Torus) :
    Differentiable ℂ (fun w => product f g (a w) x) := by
  obtain ⟨z,rfl⟩ := L.proj_onto x
  simp only [eval,mixed]
  have b : Differentiable ℂ (fun t => z + a t) := ha.const_add z
  exact ((f.lines _ b).mul_const _).mul
    ((((innerSL ℂ z).differentiable.comp b).const_mul (-(π:ℂ))).cexp)

def mean (u : V) := average L.μ (product f g u)

theorem mean_swap (u : V) : conj (mean f g u) = mean g f (-u) := by
  rw [mean,mean,average_apply,average_apply,← integral_conj]
  simp_rw [← swap]
  exact integral_add_right_eq_self _ _

theorem mean_constant (u : V) : mean f g u = mean f g 0 := by
  let a := fun t : ℂ => t • u
  have da : Differentiable ℂ a := differentiable_id.smul_const _
  have h : Differentiable ℂ (fun z => mean f g (a z)) :=
    average_entire L.μ _ ((product_continuous f g).comp da.continuous) (product_entire f g a da)
  have k : Differentiable ℂ (fun z => conj (mean f g (a z))) := by
    simp_rw [mean_swap]
    exact average_entire L.μ _ ((product_continuous g f).comp da.neg.continuous)
      (product_entire g f _ da.neg)
  simpa [a] using constant_of_conjugate h k 1 0

end Section
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Section.mean_constant
