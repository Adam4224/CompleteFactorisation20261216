module
public import GenusCyclicCharacterConjugation
public import RiemannJensen.Dedekind.ContinuedZeta
@[expose] public section

/-! Astra 6.2. At a simple real zero, a finite product of primitive
Dirichlet factors has a vanishing inversion-fixed factor. -/
namespace GenusCyclicCharacterDescent
open Filter RiemannJensen GenusCyclicCharacterConjugation
open scoped Topology BigOperators

variable {q : ℕ} [NeZero q]

noncomputable def factors (S : Finset (DirichletCharacter ℂ q)) (s : ℂ) : ℂ :=
  ∏ χ ∈ S, primitiveL χ s

theorem factors_differentiable (S : Finset (DirichletCharacter ℂ q)) :
    DifferentiableOn ℂ (factors S) ({1}ᶜ : Set ℂ) := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  refine DifferentiableAt.fun_finsetProd fun χ _ => ?_
  exact ((GenusCyclicCharacterConjugation.differentiableOn χ) s hs).differentiableAt
    (isOpen_compl_singleton.mem_nhds hs)

theorem inherits (S T : Finset (DirichletCharacter ℂ q))
    (inverse : ∀ χ ∈ S, χ⁻¹ ∈ S)
    (fixed : ∀ χ ∈ S, χ⁻¹ = χ → χ ∈ T)
    (Z : ℂ → ℂ) (diff : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ))
    (agreement : ∀ s : ℂ, 1 < s.re → Z s = factors S s)
    {β : ℝ} (off : β ≠ 1) (zero : Z (β:ℂ)=0) (simple : deriv Z (β:ℂ)≠0) :
    factors T (β:ℂ)=0 := by
  classical
  have hOff : (β:ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    intro h
    exact off (by simpa using congrArg Complex.re h)
  have nh := isOpen_compl_singleton.mem_nhds hOff
  have eq := continuation_unique_off_one Z (factors S) diff (factors_differentiable S) agreement
  have prodZero : factors S (β:ℂ)=0 := (eq hOff).symm.trans zero
  obtain ⟨χ, member, vanish⟩ := Finset.prod_eq_zero_iff.mp prodZero
  by_cases fix : χ⁻¹=χ
  · exact Finset.prod_eq_zero (fixed χ member fix) vanish
  have memInv : χ⁻¹ ∈ S.erase χ := Finset.mem_erase.mpr ⟨fix,inverse _ member⟩
  let rest := (S.erase χ).erase χ⁻¹
  have split (s : ℂ) : factors S s = (primitiveL χ s * primitiveL χ⁻¹ s) * factors rest s := by
    unfold factors
    rw [← Finset.mul_prod_erase _ _ member, ← Finset.mul_prod_erase _ _ memInv, mul_assoc]
  have germ : Z =ᶠ[𝓝 (β:ℂ)] fun s => (primitiveL χ s * primitiveL χ⁻¹ s) * factors rest s := by
    filter_upwards [nh] with s hs
    exact (eq hs).trans (split s)
  have invZero : primitiveL χ⁻¹ (β:ℂ)=0 := by rw [inv_value χ off,vanish,map_zero]
  have d₁ := ((GenusCyclicCharacterConjugation.differentiableOn χ) _ hOff).differentiableAt nh
  have d₂ := ((GenusCyclicCharacterConjugation.differentiableOn χ⁻¹) _ hOff).differentiableAt nh
  have d₃ := ((factors_differentiable rest) _ hOff).differentiableAt nh
  have der := (((d₁.hasDerivAt.mul d₂.hasDerivAt).mul d₃.hasDerivAt).congr_of_eventuallyEq germ).deriv
  exact (simple (by simpa [vanish,invZero] using der)).elim

end GenusCyclicCharacterDescent

#print axioms GenusCyclicCharacterDescent.inherits
