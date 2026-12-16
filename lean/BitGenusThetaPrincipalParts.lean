module

public import BitGenusThetaZeros

@[expose] public section

/-! A principal-parts criterion for the quintic construction.
Only the first obstruction space and a degree bound for zeros enter.
No dimension formula for the spaces of functions is assumed. -/
noncomputable section
namespace BitGenusThetaSections
open Module BitGenusGeometricMark
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {U K : Type} [Field K]

structure PrincipalParts (V : Submodule K (U → K)) where
  part : V →ₗ[K] (Fin 5 → K)
  obstruction : (Fin 5 → K) →ₗ[K] (Fin 2 → K)
  lift : obstruction.ker ≤ part.range
  constants : part.ker ≠ ⊥

theorem PrincipalParts.lower {V : Submodule K (U → K)} [Module.Finite K V]
    (P : PrincipalParts V) : 4 ≤ finrank K V := by
  have a := P.part.finrank_range_add_finrank_ker
  have b := P.obstruction.finrank_range_add_finrank_ker
  have c := P.obstruction.range.finrank_le
  have d := Submodule.finrank_mono P.lift
  have e := Submodule.one_le_finrank_iff.mpr P.constants
  rw [finrank_fin_fun] at b c
  omega

variable {D : Curve} {p : ℕ} [Fact p.Prime] [CharP K p]

namespace Line

structure LocalData (B : Line p K D) (r : Mark D) extends Filtration (B.x r) where
  parts : PrincipalParts (pole 5)
  degree : ∀ n, ZeroBound (pole n) n
  involution : ∀ n, ∀ g ∈ pole n, g ∘ affineFlip r ∈ pole n
  galois : ∀ g ∈ pole 5, ∃ h ∈ pole 5, ∀ u, g (affineF r u) = frobenius K p (h u)

def LocalData.functions [Infinite K] {B : Line p K D} {r : Mark D} (L : B.LocalData r)
    (six : Nat.card {u // D.invol u = u} = 6) : B.Functions r := by
  have H := B.cover r six
  have v := dimension (m := 3) (l := 1) H _ (L.degree 5) (L.involution 5) (by decide) (by decide)
  have w := dimension (m := 6) (l := 3) H _ (L.degree 10) (L.involution 10) (by decide) (by decide)
  let : Module.Finite K (L.pole 5) := v.1
  exact {
    V := L.pole 5
    W := L.pole 10
    finiteV := v.1
    finiteW := w.1
    boundV := v.2
    boundW := w.2
    quadratic := L.toFiltration.polynomials (by decide)
    quintic := L.toFiltration.polynomials (by decide)
    products := fun _ hg _ hh => L.mul hg hh
    stable := L.involution 5
    separates := separates_five H _ (L.involution 5) (L.degree 5) L.parts.lower
    frobenius_stable := L.galois }

end Line
end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.Line.LocalData.functions
