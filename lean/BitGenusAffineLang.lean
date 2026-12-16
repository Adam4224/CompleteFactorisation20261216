module

public import CantorRawQuinticFibre
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect

@[expose] public section

/-! Effective form of descent for a marked hyperelliptic equation. If the
coefficient Frobenius is an affine-square change, solve the two multiplicative
equations and the translation equation over an algebraic closure. The resulting
equation has coefficients in the prime field. -/
noncomputable section
namespace BitGenusAffineLang
open Polynomial CantorRawQuinticOrbit CantorPointCountField
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500

variable {k K : Type*} [Field k] [Field K]

theorem fixed_iff [Finite k] (i : k →+* K) {q : ℕ} (size : Nat.card k = q) (x : K) :
    x ^ q = x ↔ x ∈ Set.range i := by
  let : Fintype k := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at size
  have big : 1 < q := size ▸ Fintype.one_lt_card
  have fixed (z : k) : i z ^ q = i z := by
    rw [← size, ← map_pow, FiniteField.pow_card]
  let P : K[X] := X^q - X
  have pn : P ≠ 0 := X_pow_sub_X_ne_zero big
  have roots : (Finset.univ.image i) = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr ((mem_roots pn).mpr (by simp [IsRoot, P, fixed]))
    · rw [Finset.card_image_of_injective _ i.injective, Finset.card_univ, size]
      exact ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans_eq
        (natDegree_X_pow_sub_X big)
  constructor
  · intro hx
    have mem : x ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr
      ((mem_roots pn).mpr (by simp [IsRoot, P, hx]))
    rw [← roots] at mem
    obtain ⟨z, _, eq⟩ := Finset.mem_image.mp mem
    exact ⟨z, eq⟩
  · rintro ⟨z,rfl⟩
    exact fixed z

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem prime_descent (i : Base p →+* K) (g : K[X])
    (stable : g.map (frobenius K p) = g) : ∃ f : (Base p)[X], f.map i = g := by
  apply (mem_lifts g).mp
  apply (lifts_iff_coeff_lifts g).mpr
  intro n
  apply (fixed_iff i (Nat.card_zmod p) _).mp
  change frobenius K p (g.coeff n) = _
  rw [← coeff_map, stable]

section Closed
variable [IsAlgClosed K]

private theorem scale_solution (p : ℕ) [Fact p.Prime] (a : Kˣ) :
    ∃ u : Kˣ, (a : K) * (u : K)^p = u := by
  have big := (Fact.out : p.Prime).one_lt
  obtain ⟨x, h⟩ := IsAlgClosed.exists_pow_nat_eq ((a : K)⁻¹) (show 0 < p-1 by omega)
  have nz : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (show p-1 ≠ 0 by omega)] at h
    exact inv_ne_zero (Units.ne_zero a) h.symm
  refine ⟨Units.mk0 x nz, ?_⟩
  change (a : K) * x^p = x
  rw [show x^p = x^(p-1)*x by rw [← pow_succ, Nat.sub_add_cancel (by omega)], h,
    ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]

private theorem offset_solution (p : ℕ) [Fact p.Prime] (a : Kˣ) (b : K) :
    ∃ x : K, (a : K) * x^p + b = x := by
  let P : K[X] := C (a : K) * X^p - (X - C b)
  have big := (Fact.out : p.Prime).one_lt
  have high : (C (a : K) * X^p).natDegree = p := by
    rw [natDegree_C_mul (Units.ne_zero _), natDegree_X_pow]
  have pd : P.natDegree = p := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt
      (show (X - C b).natDegree < (C (a : K) * X^p).natDegree by
        rw [high, natDegree_X_sub_C]; exact big), high]
  have deg : P.degree ≠ 0 := by
    intro h
    have zero : P.natDegree = 0 := natDegree_eq_of_degree_eq_some h
    omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P deg
  simp only [IsRoot, P, eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at hx
  exact ⟨x, eq_sub_iff_add_eq.mp hx⟩

/-- Lang's equation for the affine-square action. -/
theorem lang (p : ℕ) [Fact p.Prime] [CharP K p] (d : Move K) :
    ∃ t : Move K, compose d (moveMap (frobenius K p) t) = t := by
  obtain ⟨u,hu⟩ := scale_solution p d.1
  obtain ⟨v,hv⟩ := scale_solution p d.2.1
  obtain ⟨w,hw⟩ := offset_solution p d.2.1 d.2.2
  exact ⟨(u,v,w), Prod.ext (Units.ext hu) (Prod.ext (Units.ext hv) hw)⟩

/-- A specific trivialization is retained for comparing Frobenius actions,
including the quadratic twist of the y-coordinate. -/
theorem descend (i : Base p →+* K) (f : K[X]) (d : Move K)
    (stable : f.map (frobenius K p) = transform d f) :
    ∃ (g : (Base p)[X]) (t : Move K),
      g.map i = transform t f ∧ compose d (moveMap (frobenius K p) t) = t := by
  obtain ⟨t,eq⟩ := lang p d
  have fixed : (transform t f).map (frobenius K p) = transform t f := by
    rw [transformMap, stable, transformCompose, eq]
  obtain ⟨g,hg⟩ := prime_descent i _ fixed
  exact ⟨g,t,hg,eq⟩

omit [CharP K p] in
theorem good (i : Base p →+* K) {f : K[X]} (sf : Squarefree f) (deg : f.natDegree = 5)
    {g : (Base p)[X]} {t : Move K} (eq : g.map i = transform t f) :
    Squarefree g ∧ g.natDegree = 5 := by
  have mapped : Squarefree (g.map i) := eq.symm ▸ CantorRawQuinticOrbit.squarefree t sf
  have sep : (g.map i).Separable := PerfectField.separable_iff_squarefree.mpr mapped
  refine ⟨((separable_map i).mp sep).squarefree, ?_⟩
  rw [← natDegree_map_eq_of_injective i.injective, eq, CantorRawQuinticOrbit.degree, deg]
end Closed
end BitGenusAffineLang

set_option linter.hashCommand false in
#print axioms BitGenusAffineLang.descend
