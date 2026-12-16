module

public import BitGenusThetaCoordinates

@[expose] public section

/-! From the nonspecial Riemann–Roch dimensions to the functions used in
the coordinate construction. Two evaluations on L(5P) are independent
because their common kernel is L(5P−Q−Q') of degree three. -/
noncomputable section
namespace BitGenusThetaSections
open Module Polynomial BitGenusGeometricMark
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {K U : Type} [Field K]

def atOne (V : Submodule K (U → K)) (u : U) : V →ₗ[K] K where
  toFun z := z.val u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vanish (V : Submodule K (U → K)) (u v : U) :=
  (atOne V u).ker ⊓ (atOne V v).ker

theorem separation (V : Submodule K (U → K)) [Module.Finite K V] (d : finrank K V = 4)
    (u v : U) (h : finrank K (vanish V u v) ≤ 2) : ∃ g ∈ V, g v ≠ g u := by
  by_contra! no
  have eq : atOne V v = atOne V u := LinearMap.ext (fun z => no z.val z.property)
  rw [vanish,eq,inf_idem] at h
  have dim := (atOne V u).finrank_range_add_finrank_ker
  have le := (atOne V u).range.finrank_le
  rw [Module.finrank_self] at le
  omega

structure Filtration (x : U → K) where
  pole : ℕ → Submodule K (U → K)
  mono : Monotone pole
  one : (1 : U → K) ∈ pole 0
  mul : ∀ {m n} {g h : U → K}, g ∈ pole m → h ∈ pole n → g * h ∈ pole (m+n)
  doublePole : x ∈ pole 2

variable {x : U → K}

theorem Filtration.powers (L : Filtration x) (n : ℕ) : x^n ∈ L.pole (2*n) := by
  induction n with
  | zero => simpa using L.one
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ]
    exact L.mul ih L.doublePole

theorem Filtration.polynomials (L : Filtration x) {k n : ℕ} (bound : 2*(k-1) ≤ n)
    (a : Poly K k) : value x a ∈ L.pole n := by
  by_cases e : a.val = 0
  · rw [show value x a = 0 by funext z; simp [value,e]]
    exact (L.pole n).zero_mem
  have h := (natDegree_lt_iff_degree_lt e).mpr (mem_degreeLT.mp a.property)
  have eq : value x a = ∑ j ∈ Finset.range k, a.val.coeff j • x^j := by
    funext z
    simp only [value,eval_eq_sum_range' h,Finset.sum_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
  rw [eq]
  apply Submodule.sum_mem
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact (L.pole n).smul_mem _ (L.mono (show 2*j ≤ n by omega) (L.powers j))

variable {D : Curve} {p : ℕ} [Fact p.Prime] [CharP K p]

namespace Line

structure Poles (B : Line p K D) (r : Mark D) extends Filtration (B.x r) where
  finite : ∀ n, Module.Finite K (pole n)
  nonspecial : ∀ n, 2 < n → finrank K (pole n) = n - 1
  twoZeros : ∀ u v, u ≠ v → finrank K (vanish (pole 5) u v) ≤ 2
  involution : ∀ g ∈ pole 5, g ∘ affineFlip r ∈ pole 5
  galois : ∀ g ∈ pole 5, ∃ h ∈ pole 5, ∀ u, g (affineF r u) = frobenius K p (h u)

def Poles.functions {B : Line p K D} {r : Mark D} (L : B.Poles r) : B.Functions r where
  V := L.pole 5
  W := L.pole 10
  finiteV := L.finite _
  finiteW := L.finite _
  boundV := (L.nonspecial 5 (by decide)).le
  boundW := (L.nonspecial 10 (by decide)).le
  quadratic := L.toFiltration.polynomials (by decide)
  quintic := L.toFiltration.polynomials (by decide)
  products _ hg _ hh := L.mul hg hh
  stable := L.involution
  separates u ne := by
    let := L.finite 5
    exact separation _ (L.nonspecial 5 (by decide)) _ _ (L.twoZeros _ _ ne.symm)
  frobenius_stable := L.galois

end Line
end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.Line.Poles.functions
