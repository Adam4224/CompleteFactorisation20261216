module

public import PairGeometry
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Integral fibres of evaluation at two primitive rational points. -/
noncomputable section
open Polynomial
open scoped Polynomial
namespace EvaluationKernel

/-- Dehomogenization at Y = 1 sends the vanishing linear form to this polynomial. -/
def line (a b : ℤ) : ℤ[X] := C b * X - C a

def atPoint (a b : ℤ) (f : ℤ[X]) : ℚ :=
  f.eval₂ (Int.castRingHom ℚ) ((a:ℚ)/b)

theorem primitiveLine (a b u v : ℤ) (h : u*a+v*b = 1) : (line a b).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hd
  have hc := (C_dvd_iff_dvd_coeff r (line a b)).mp hd
  have ha : r ∣ a := by simpa [line,coeff_sub] using hc 0
  have hC : (Polynomial.C a : ℤ[X]).coeff 1 = 0 := by simp only [coeff_C, one_ne_zero, if_false]
  have hb : r ∣ b := by
    simpa only [line, coeff_sub, hC, sub_zero, coeff_C_mul, coeff_X_one, mul_one] using hc 1
  apply isUnit_of_dvd_one
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)

theorem degreeLine (a b : ℤ) (hb : b ≠ 0) : (line a b).natDegree = 1 := by
  rw [line, sub_eq_add_neg, ← C_neg, natDegree_add_C, natDegree_C_mul_X _ hb]

theorem lineNonzero (a b : ℤ) (hb : b ≠ 0) : line a b ≠ 0 := by
  intro h
  have h' := degreeLine a b hb
  simp [h] at h'

/-- Gauss's lemma gives an integral quotient for arbitrary dividend content. -/
theorem lineDivides (a b u v : ℤ) (hb : b ≠ 0) (prim : u*a+v*b=1) (f : ℤ[X]) :
    line a b ∣ f ↔ atPoint a b f = 0 := by
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hz : atPoint a b (line a b) = 0 := by
    simp only [atPoint, line, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom]
    field_simp [hb'] <;> ring
  constructor
  · rintro ⟨g,rfl⟩
    unfold atPoint at *
    rw [eval₂_mul, hz, zero_mul]
  intro root
  by_cases hf : f=0
  · simp [hf]
  have hprim := primitiveLine a b u v prim
  apply dvd_trans _ f.primPart_dvd
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim).mpr
  have inj : Function.Injective (Int.castRingHom ℚ) := @Int.cast_injective ℚ _ _
  have rh := eval₂_primPart_eq_zero (f := Int.castRingHom ℚ) inj hf root
  have fac : X - C ((a:ℚ)/b) ∣ f.primPart.map (Int.castRingHom ℚ) := by
    apply dvd_iff_isRoot.mpr
    simpa only [IsRoot, eval_map] using rh
  have hm : (line a b).map (Int.castRingHom ℚ) = C (b:ℚ) * (X - C ((a:ℚ)/b)) := by
    simp only [line, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, mul_sub, ← C_mul, Int.coe_castRingHom]
    congr 2
    field_simp [hb']
  rw [hm]
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb')).mul_left_dvd.mpr fac

private theorem otherPoint (a b A B : ℤ) (hB : B ≠ 0) (h : a*B-A*b ≠ 0) :
    atPoint A B (line a b) ≠ 0 := by
  have hB' : (B:ℚ) ≠ 0 := by exact_mod_cast hB
  intro eq
  simp only [atPoint,line,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom] at eq
  apply h
  apply (Int.cast_injective (α := ℚ))
  push_cast
  field_simp [hB'] at eq
  linarith

theorem twoPointKernel (a b A B u v U V : ℤ) (hb : b ≠ 0) (hB : B ≠ 0)
    (h1 : u*a+v*b=1) (h2 : U*A+V*B=1) (distinct : a*B-A*b ≠ 0) (f : ℤ[X]) :
    (atPoint a b f = 0 ∧ atPoint A B f = 0) ↔
      ∃ g : ℤ[X], f = (line a b * line A B) * g := by
  constructor
  · rintro ⟨z1,z2⟩
    obtain ⟨g,rfl⟩ := (lineDivides _ _ _ _ hb h1 _).mpr z1
    have hz : atPoint A B g = 0 := by
      unfold atPoint at z2
      rw [eval₂_mul] at z2
      exact (mul_eq_zero.mp z2).resolve_left (otherPoint _ _ _ _ hB distinct)
    obtain ⟨h,rfl⟩ := (lineDivides _ _ _ _ hB h2 _).mpr hz
    exact ⟨h,(mul_assoc _ _ _).symm⟩
  · rintro ⟨g,rfl⟩
    constructor
    · exact (lineDivides _ _ _ _ hb h1 _).mp ⟨_, mul_assoc _ _ _⟩
    · exact (lineDivides _ _ _ _ hB h2 _).mp ⟨line a b*g, by ring⟩

/-- The full lattice is parametrized without a finite-index ambiguity, with the exact degree bound. -/
theorem kernelCoordinates (a b A B u v U V : ℤ) (hb : b ≠ 0) (hB : B ≠ 0)
    (h1 : u*a+v*b=1) (h2 : U*A+V*B=1) (distinct : a*B-A*b ≠ 0) (d : ℕ) (f : ℤ[X])
    (hdeg : f.natDegree ≤ d+2) (z1 : atPoint a b f=0) (z2 : atPoint A B f=0) :
    ∃! g : ℤ[X], g.natDegree ≤ d ∧ f = (line a b * line A B) * g := by
  obtain ⟨g,hg⟩ := (twoPointKernel _ _ _ _ _ _ _ _ hb hB h1 h2 distinct f).mp ⟨z1,z2⟩
  have hp := mul_ne_zero (lineNonzero a b hb) (lineNonzero A B hB)
  refine ⟨g,⟨?_,hg⟩,?_⟩
  · by_cases gz : g=0
    · simp [gz]
    rw [hg, natDegree_mul hp gz, natDegree_mul (lineNonzero a b hb) (lineNonzero A B hB),
      degreeLine _ _ hb, degreeLine _ _ hB] at hdeg
    omega
  · intro y hy
    exact mul_left_cancel₀ hp (hy.2.symm.trans hg)


/-- Coefficients in ascending powers of X after dehomogenization. -/
def polynomial : PairGeometry.Form d → ℤ[X]
  | .scalar c => C c
  | .extend f c => X * polynomial f + C c

theorem degreePolynomial (f : PairGeometry.Form d) : (polynomial f).natDegree ≤ d := by
  induction f with
  | scalar => simp [polynomial]
  | extend f c ih =>
    rw [polynomial, natDegree_add_C]
    have h : ((X : ℤ[X]) * polynomial f).natDegree ≤ X.natDegree (R := ℤ) + (polynomial f).natDegree := natDegree_mul_le
    rw [natDegree_X] at h
    omega

theorem homogeneousEvaluation (f : PairGeometry.Form d) (a b : ℤ) (hb : b ≠ 0) :
    (PairGeometry.value f a b : ℚ) = (b:ℚ)^d * atPoint a b (polynomial f) := by
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  induction f with
  | scalar c => simp only [polynomial, PairGeometry.value, atPoint,eval₂_C, Int.coe_castRingHom,pow_zero,one_mul]
  | @extend k f c ih =>
    unfold atPoint at *
    simp only [polynomial, PairGeometry.value, Int.cast_add, Int.cast_mul,Int.cast_pow, eval₂_add,
      eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom, ih, pow_succ]
    field_simp [hb'] <;> ring

theorem formKernel (f : PairGeometry.Form (d+2)) (a b A B u v U V : ℤ)
    (hb : b ≠ 0) (hB : B ≠ 0) (h1 : u*a+v*b=1) (h2 : U*A+V*B=1)
    (distinct : a*B-A*b ≠ 0) :
    (PairGeometry.value f a b=0 ∧ PairGeometry.value f A B=0) ↔
      ∃! g : ℤ[X], g.natDegree ≤ d ∧ polynomial f=(line a b*line A B)*g := by
  have oneRoot (x y : ℤ) (hy : y ≠ 0) :
      PairGeometry.value f x y=0 ↔ atPoint x y (polynomial f)=0 := by
    have h := homogeneousEvaluation f x y hy
    have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast hy
    constructor
    · intro hv
      rw [hv,Int.cast_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hy')
    · intro hz
      rw [hz,mul_zero] at h
      exact_mod_cast h
  rw [oneRoot a b hb,oneRoot A B hB]
  constructor
  · rintro ⟨z1,z2⟩
    exact kernelCoordinates _ _ _ _ _ _ _ _ hb hB h1 h2 distinct d _ (degreePolynomial f) z1 z2
  · rintro ⟨g,⟨_,hg⟩,_⟩
    exact (twoPointKernel _ _ _ _ _ _ _ _ hb hB h1 h2 distinct _).mpr ⟨g,hg⟩

#print axioms formKernel
#print axioms twoPointKernel
#print axioms kernelCoordinates
end EvaluationKernel
