module

public import BitGenusCMFourier
public import BitGenusCMSection

@[expose] public section

/-! Fourier uniqueness on a principally polarized complex torus.
The polarization identifies all the required frequencies with periods. -/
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

instance closed : IsClosed (L.lattice.toAddSubgroup : Set V) := by
  let : DiscreteTopology L.lattice.toAddSubgroup := L.discrete
  exact AddSubgroup.isClosed_of_discreteTopology

theorem quotient : Topology.IsQuotientMap L.proj := QuotientAddGroup.isQuotientMap_mk _

def descend (f : V → ℂ) (hc : Continuous f) (h : ∀ x m, f (x+L.ι m) = f x) :
    C(L.Torus,ℂ) := by
  let g : L.Torus → ℂ := fun z => f (L.proj_onto z).choose
  have e : g ∘ L.proj = f := by
    funext z
    let y := (L.proj_onto (L.proj z)).choose
    have eq : L.proj y = L.proj z := (L.proj_onto (L.proj z)).choose_spec
    rw [← sub_eq_zero,← map_sub,proj_zero] at eq
    obtain ⟨m,hm⟩ := eq
    change f y = f z
    exact (congrArg f (show y = z + L.ι m by rw [hm]; abel)).trans (h z m)
  exact ⟨g,L.quotient.continuous_iff.mpr (e.symm ▸ hc)⟩

theorem descend_proj (f : V → ℂ) (hc : Continuous f) (h : ∀ x m, f (x+L.ι m) = f x)
    (z : V) : L.descend f hc h (L.proj z) = f z := by
  let y := (L.proj_onto (L.proj z)).choose
  have eq : L.proj y = L.proj z := (L.proj_onto (L.proj z)).choose_spec
  rw [← sub_eq_zero,← map_sub,proj_zero] at eq
  obtain ⟨m,hm⟩ := eq
  exact (congrArg f (show y = z + L.ι m by rw [hm]; abel)).trans (h z m)

theorem proj_ext {f g : C(L.Torus,ℂ)} (e : ∀ z, f (L.proj z) = g (L.proj z)) : f = g := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨z,rfl⟩ := L.proj_onto x
  exact e z

def wave (v z : V) := Complex.exp ((E v z : ℂ) * (2 * π * Complex.I))

theorem wave_add (v z w : V) : wave v (z+w) = wave v z * wave v w := by
  simp only [wave,← functional_apply,map_add,Complex.ofReal_add,add_mul,Complex.exp_add]

def character (m : M) : C(L.Torus,ℂ) :=
  L.descend (wave (L.ι m)) (by unfold wave E; fun_prop) (by
    intro z x
    rw [wave_add]
    simp only [wave,L.integral,Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I,mul_one])

theorem character_eval (m : M) (z : V) : L.character m (L.proj z) = wave (L.ι m) z :=
  L.descend_proj _ _ _ _

theorem character_zero : L.character 0 = 1 := by
  apply L.proj_ext
  intro z
  simp [character_eval,wave,E]

theorem character_add (x y : M) : L.character (x+y) = L.character x * L.character y := by
  apply L.proj_ext
  intro z
  simp only [ContinuousMap.mul_apply,character_eval,wave,E,map_add,inner_add_left,
    Complex.add_im,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem character_neg (x : M) : L.character (-x) = star (L.character x) := by
  apply L.proj_ext
  intro z
  change L.character (-x) (L.proj z) = conj (L.character x (L.proj z))
  rw [character_eval,character_eval,wave,wave,← Complex.exp_conj,map_neg,E,E,inner_neg_left,
    Complex.neg_im,Complex.ofReal_neg]
  simp [map_ofNat]

theorem separate (x y : L.Torus) (ne : x ≠ y) : ∃ m, L.character m x ≠ L.character m y := by
  by_contra! same
  obtain ⟨v,rfl⟩ := L.proj_onto x
  obtain ⟨w,rfl⟩ := L.proj_onto y
  apply ne
  rw [← sub_eq_zero,← map_sub,proj_zero,self_dual]
  intro m
  have e := same m
  rw [character_eval,character_eval,wave,wave,← div_eq_one_iff_eq (Complex.exp_ne_zero _),
    ← Complex.exp_sub,← sub_mul,← Complex.ofReal_sub,← functional_apply,← functional_apply,
    ← map_sub,Complex.exp_eq_one_iff] at e
  obtain ⟨n,en⟩ := e
  refine ⟨n,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  have nn : (2 * π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact mul_right_cancel₀ nn en

abbrev μ : Measure L.Torus := Measure.addHaar

theorem unique (f : C(L.Torus,ℂ)) (h : ∀ m, average L.μ (f * L.character m) = 0) : f = 0 :=
  fourier_unique L.μ L.character L.character_zero L.character_add L.character_neg L.separate f h

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.unique
