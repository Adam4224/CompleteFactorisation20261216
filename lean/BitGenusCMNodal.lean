module

public import BitGenusCMQuartetDivisor
public import BitGenusCMQuartetParity
public import BitGenusThetaFibre

@[expose] public section

/-! A section through all six branches and one further ordinary fibre.
Its square is a constant times four secants. -/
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
variable (B : Line p (Closure p) (curve D J ord reg))
variable {r : (thetaSet D J ord reg).Branch}
variable (E : (thetaSet D J ord reg).BranchOrder r)

theorem branch_inj : Function.Injective (ordinate D J ord reg B ∘ E.x) := by
  intro i j h
  apply E.inj
  apply Subtype.ext
  exact ((B.fibers (E.x j) (E.x i)).mp h).elim id (fun e => e.trans (E.a j).property)

def Through (u : (thetaSet D J ord reg).S) (U : Quartet (surface D J)) :=
  ∀ z, quart D J ord reg U z = 0 ↔ (thetaSet D J ord reg).flip z = z ∨ B.q z = B.q u

def chord (u v : (thetaSet D J ord reg).S) :=
  sec D J ord reg ((thetaSet D J ord reg).sum (u,v))

theorem nodal {u : (thetaSet D J ord reg).S} (nu : (thetaSet D J ord reg).flip u ≠ u) :
    ∃ U : Quartet (surface D J), Through D J ord reg B u U ∧
      ∃ c : κ D.place.V, c ≠ 0 ∧ ∀ z, quart D J ord reg U z ^ 2 =
        c * (chord D J ord reg r.val (E.x 0) z * chord D J ord reg (E.x 1) (E.x 2) z *
          chord D J ord reg (E.x 3) u z *
          chord D J ord reg (E.x 4) ((thetaSet D J ord reg).flip u) z) := by
  obtain ⟨U,c,hc,hz,h⟩ := balanced_lift D J ord reg _ _ _ _ (E.balance u)
  have z : Through D J ord reg B u U := fun x => ((hz x).trans (E.locus nu x)).trans
    (or_congr Iff.rfl (B.fibers _ _).symm)
  have odd := quart_odd D J ord reg B E.x (branch_inj D J ord reg B E)
    (fun i => (E.a i).property) U (fun i => (z _).mpr (.inl (E.a i).property))
  refine ⟨U,z,-c,neg_ne_zero.mpr hc,fun x => ?_⟩
  have law := h x
  rw [odd,Pi.neg_apply,mul_neg,← sq] at law
  unfold chord
  rw [neg_mul,← law,neg_neg]

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.nodal
