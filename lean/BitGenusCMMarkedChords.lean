module

public import BitGenusCMQuotientY
public import BitGenusThetaChords

@[expose] public section

/-! Express the marked secant and the affine secants in one frame. -/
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

namespace Chart
variable {D J ord reg} (P : Chart D J ord reg) (r : Mark (curve D J ord reg))

abbrev root (r : Mark (curve D J ord reg)) : (thetaSet D J ord reg).Branch :=
  ⟨r.point,r.branch⟩

abbrev pt (u : Away r) : (thetaSet D J ord reg).S := u.val

def node (E : (thetaSet D J ord reg).BranchOrder (root r)) (i : Fin 5) : Away r :=
  ⟨E.x i,(E.mark_ne i).symm⟩

theorem finite_mark : ∃ b, P.line.q r.point = some b := by
  cases e : P.line.q r.point with
  | some b => exact ⟨b,rfl⟩
  | none =>
    have h := (P.line.fibers _ _).mp (P.infinity.trans e.symm)
    have eq : P.centre = r.point := h.elim id (fun v => v.trans r.branch)
    exact (P.regular (eq.trans (r.branch.symm.trans (congrArg (curve D J ord reg).invol eq.symm)))).elim

theorem chord_mem (x y : (thetaSet D J ord reg).S) : chord D J ord reg x y ∈ P.data.V := by
  change _ ∈ P.data.toNet.V
  rw [P.same]
  exact net_mem D J ord reg _

theorem chord_zeros (x y : (thetaSet D J ord reg).S) (ne : P.line.q x ≠ P.line.q y)
    (z : (thetaSet D J ord reg).S) :
    chord D J ord reg x y z = 0 ↔ P.line.q z = P.line.q x ∨ P.line.q z = P.line.q y := by
  have n : y ≠ (thetaSet D J ord reg).flip x :=
    fun h => ne ((P.line.fibers _ _).mpr (.inr h)).symm
  exact ((paired_zero D J ord reg _ _).trans ((thetaSet D J ord reg).secant x y z n)).trans
    (or_congr (P.line.fibers x z).symm (P.line.fibers y z).symm)

variable {b₀ : Closure p} (h : P.line.q r.point = some b₀) (L : P.data.Frame b₀)
include h

theorem affine (u : Away r) :
    ordinate D J ord reg P.line (pt r u) = param (some b₀) (P.line.x r u) := by
  rw [← h,P.line.param_x]

theorem first (u : Away r) :
    ∃ c : κ D.place.V, c ≠ 0 ∧ ∀ z : Away r,
      chord D J ord reg (root r).val (pt r u) (pt r z) =
        c * L.l (pt r z) * residueEmbedding D (P.line.x r z - P.line.x r u) := by
  have e := P.chord_zeros (root r).val (pt r u) (P.line.disjoint r u).symm
  obtain ⟨c,hc,a⟩ := P.data.linear_chord L (P.line.x r u) (P.chord_mem _ _) (fun z =>
    (e z).trans (or_congr (by rw [← h]) (by rw [← P.affine r h u])))
  exact ⟨c,hc,fun z => a _ _ (P.affine r h z)⟩

theorem second (u v : Away r) (ne : P.line.x r u ≠ P.line.x r v) :
    ∃ c : κ D.place.V, c ≠ 0 ∧ ∀ z : Away r,
      chord D J ord reg (pt r u) (pt r v) (pt r z) =
        c * L.l (pt r z) * residueEmbedding D
          ((P.line.x r z - P.line.x r u) * (P.line.x r z - P.line.x r v)) := by
  have d : P.line.q u.val ≠ P.line.q v.val := by
    rw [← P.line.param_x r u,← P.line.param_x r v]
    exact (param_inj _).ne ne
  have e := P.chord_zeros (pt r u) (pt r v) d
  obtain ⟨c,hc,a⟩ := P.data.quadratic_chord L _ _ ne (P.chord_mem _ _) (fun z =>
    (e z).trans (or_congr (by rw [← P.affine r h u]) (by rw [← P.affine r h v])))
  exact ⟨c,hc,fun z => a _ _ (P.affine r h z)⟩

end Chart
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.Chart.second
