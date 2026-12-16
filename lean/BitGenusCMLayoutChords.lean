module

public import BitGenusCMLayout
public import BitGenusThetaRootOrder

@[expose] public section

/-! The quintic in an arbitrary geometric coordinate and the
common-weight square formula for a section through the branches. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
open BitGenusThetaSections BitGenusCurveDescent

open Polynomial
open scoped Polynomial

namespace Layout
variable {D J ord reg} {P : Chart D J ord reg} {b₀ u v : Closure p} (L : Layout P b₀ u v)

def poly (x : Closure p) := residueEmbedding D ((branchPoly L.roots).eval x)

theorem zero (x) : L.poly x = 0 ↔ x ∈ Set.range L.roots := by
  rw [poly,map_eq_zero_iff _ (residueEmbedding D).injective,root_iff]

theorem many : {x | L.poly x ≠ 0}.Infinite := by
  rw [show {x | L.poly x ≠ 0} = (Set.range L.roots)ᶜ by
    ext t
    exact not_congr (L.zero t)]
  exact (Set.finite_range L.roots).infinite_compl

theorem ram (z) : (thetaSet D J ord reg).flip z = z ↔ branchValue L.poly (L.q z) = 0 := by
  cases h : L.q z with
  | none =>
    rw [(L.pole _).mp h,branchValue]
    exact iff_of_true L.r.property rfl
  | some t =>
    rw [branchValue,L.zero]
    constructor
    · intro e
      rcases L.order.all ⟨z,e⟩ with v|⟨i,v⟩
      · have n := (L.pole z).mpr (congrArg Subtype.val v)
        rw [h] at n
        contradiction
      rw [show z = L.order.x i from congrArg Subtype.val v,L.node] at h
      exact ⟨i,Option.some.inj h⟩
    rintro ⟨i,rfl⟩
    have e := (L.fibers (L.order.x i) z).mp (h.trans (L.node i).symm)
    have w : z = L.order.x i := e.elim id (fun t => t.trans (L.order.a i).property)
    rw [w];exact (L.order.a i).property

theorem zeros {x y : (thetaSet D J ord reg).S} (ne : L.q x ≠ L.q y) (z) :
    chord D J ord reg x y z = 0 ↔ L.q z = L.q x ∨ L.q z = L.q y :=
  (P.chord_zeros x y (mt (L.eq y x).mpr ne) z).trans
    (or_congr (L.eq x z).symm (L.eq y z).symm)

theorem first (i : Fin 5) :
    ∃ c : κ D.place.V, c ≠ 0 ∧ ∀ z t, L.q z = some t →
      chord D J ord reg L.r.val (L.order.x i) z =
        c * L.frame.w z * residueEmbedding D (t-L.roots i) := by
  have h := (L.pole L.r.val).mpr rfl
  exact L.frame.linear _ (P.chord_mem _ _) (fun z =>
    (L.zeros (x := L.r.val) (y := L.order.x i) (by rw [h,L.node];simp) z).trans
      (by rw [h,L.node]))

theorem second (i : Fin 5) {y : (thetaSet D J ord reg).S} {d}
    (hy : L.q y = some d) (ne : L.roots i ≠ d) :
    ∃ c : κ D.place.V, c ≠ 0 ∧ ∀ z t, L.q z = some t →
      chord D J ord reg (L.order.x i) y z =
        c * L.frame.w z * residueEmbedding D ((t-L.roots i)*(t-d)) := by
  exact L.frame.quadratic _ _ ne (P.chord_mem _ _) (fun z =>
    (L.zeros (x := L.order.x i) (y := y) (by rw [hy,L.node];exact mt Option.some.inj ne) z).trans
      (by rw [hy,L.node]))

end Layout
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.Layout.second
