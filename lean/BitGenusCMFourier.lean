module

public import BitGenusCMMean
public import Mathlib.Algebra.Algebra.Operations

@[expose] public section

/-! A separating group of unitary characters determines a continuous
function from its Fourier coefficients, by Stone–Weierstrass. -/
noncomputable section
namespace BitGenusCM
open MeasureTheory
open scoped Classical ComplexConjugate Pointwise
set_option autoImplicit false

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
variable {M : Type} [AddCommGroup M]

theorem dense (e : M → C(X,ℂ)) (zero : e 0 = 1) (add : ∀ x y, e (x+y) = e x * e y)
    (neg : ∀ x, e (-x) = star (e x)) (sep : ∀ x y : X, x ≠ y → ∃ m, e m x ≠ e m y) :
    closure (Submodule.span ℂ (Set.range e) : Set C(X,ℂ)) = Set.univ := by
  let S := Submodule.span ℂ (Set.range e)
  have mem (m) : e m ∈ S := Submodule.subset_span ⟨m,rfl⟩
  have one : (1 : C(X,ℂ)) ∈ S := zero ▸ mem 0
  have mul : S * S ≤ S := by
    unfold S
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    change e i * e j ∈ S
    rw [← add]
    exact mem _
  have star_closed {x} (h : x ∈ S) : star x ∈ S := by
    induction h using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; rw [← neg]; exact mem _
    | zero => rw [star_zero]; exact S.zero_mem
    | add _ _ _ _ ha hb => rw [star_add]; exact S.add_mem ha hb
    | smul _ _ _ ha => rw [star_smul]; exact S.smul_mem _ ha
  let A : StarSubalgebra ℂ C(X,ℂ) := {
    carrier := S
    add_mem' := S.add_mem
    mul_mem' := fun ha hb => mul (Submodule.mul_mem_mul ha hb)
    algebraMap_mem' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem r one
    star_mem' := star_closed }
  have separates : A.SeparatesPoints := by
    intro x y ne
    obtain ⟨m,h⟩ := sep x y ne
    exact ⟨e m,⟨e m,mem m,rfl⟩,h⟩
  exact congrArg (fun B : StarSubalgebra ℂ C(X,ℂ) => (B : Set C(X,ℂ)))
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A separates)

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem test_nonzero (g : C(X,ℂ)) {x : X} (hx : g x ≠ 0) :
    average μ (g * star g) ≠ 0 := by
  let f := g * star g
  have ev (w) : (f w).re = Complex.normSq (g w) := by
    change (g w * conj (g w)).re = _
    rw [Complex.mul_conj,Complex.ofReal_re]
  have hc : Continuous (fun w => (f w).re) := Complex.continuous_re.comp f.continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hp := integral_pos_of_integrable_nonneg_ne_zero hc hi
    (fun w => (ev w).symm ▸ Complex.normSq_nonneg _) ((ev x).symm ▸ (Complex.normSq_pos.mpr hx).ne')
  have eq : (∫ w, (f w).re ∂μ) = (average μ f).re := integral_re (map_integrable μ f)
  intro bad
  change average μ f = 0 at bad
  rw [eq,bad,Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem fourier_unique (e : M → C(X,ℂ)) (zero : e 0 = 1) (add : ∀ x y, e (x+y) = e x * e y)
    (neg : ∀ x, e (-x) = star (e x)) (sep : ∀ x y : X, x ≠ y → ∃ m, e m x ≠ e m y)
    (g : C(X,ℂ)) (coeff : ∀ m, average μ (g * e m) = 0) : g = 0 := by
  have incl : (Submodule.span ℂ (Set.range e) : Set C(X,ℂ)) ⊆
      {f | average μ (g * f) = 0} := by
    intro z hz
    change average μ (g * z) = 0
    induction hz using Submodule.span_induction with
    | mem _ h => obtain ⟨m,rfl⟩ := h; exact coeff _
    | zero => rw [mul_zero,map_zero]
    | add _ _ _ _ ha hb => rw [mul_add,map_add,ha,hb,add_zero]
    | smul _ _ _ ha => rw [mul_smul_comm,map_smul,ha,smul_zero]
  have all := closure_minimal incl (isClosed_eq
    ((average μ).continuous.comp (continuous_const.mul continuous_id)) continuous_const)
  rw [dense e zero add neg sep] at all
  ext x
  by_contra bad
  exact test_nonzero μ g (x := x) bad (all (Set.mem_univ (star g)))

end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.fourier_unique
