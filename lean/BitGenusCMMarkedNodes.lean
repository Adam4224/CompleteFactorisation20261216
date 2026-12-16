module

public import BitGenusCMMarkedChords
public import BitGenusThetaYPatch

@[expose] public section

/-! The five affine branch values are distinct. -/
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
variable (E : (thetaSet D J ord reg).BranchOrder (root r))

def roots (i : Fin 5) := P.line.x r (node r E i)

theorem node_fix (i : Fin 5) : affineFlip r (node r E i) = node r E i :=
  Subtype.ext (E.a i).property

theorem distinct : Function.Injective (P.roots r E) := by
  intro i j h
  have eq := ((P.line.cover r (ramification D J ord reg)).fibers (node r E j) (node r E i)).mp h
  apply E.inj
  apply Subtype.ext
  exact congrArg (fun t : Away r => t.val) (eq.elim id (fun e => e.trans (node_fix r E j)))

theorem ordinary {u : Away r} (nu : affineFlip r u ≠ u) (i : Fin 5) :
    P.roots r E i ≠ P.line.x r u := by
  intro h
  have eq := ((P.line.cover r (ramification D J ord reg)).fibers (node r E i) u).mp h.symm
  obtain rfl := eq.elim id (fun e => e.trans (node_fix r E i))
  exact nu (node_fix r E i)

theorem nonvanishing {u : Away r} (nu : affineFlip r u ≠ u) :
    (branchPoly (P.roots r E)).eval (P.line.x r u) ≠ 0 := by
  have h (i) := sub_ne_zero.mpr (P.ordinary r E nu i).symm
  simp only [branchPoly,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h _) (mul_ne_zero (h _) (h _))) (h _)) (h _)

theorem x_flip (u : Away r) : P.line.x r (affineFlip r u) = P.line.x r u :=
  (P.line.cover r (ramification D J ord reg)).same _

theorem col_fixed {u : Away r} (fu : affineF r u = u) :
    F J ((thetaSet D J ord reg).sum ((root r).val,pt r u)) =
      (thetaSet D J ord reg).sum ((root r).val,pt r u) := by
  let C := curve D J ord reg
  have e : C.F u.val = u.val := congrArg Subtype.val fu
  have h := abel_F D J ord reg (r.point,u.val)
  change (abel D J ord reg).d (C.F r.point,C.F u.val) = _ at h
  have v : C.F r.point = r.point := r.fixed
  rw [v,e] at h
  exact h.symm

end Chart
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.Chart.col_fixed
