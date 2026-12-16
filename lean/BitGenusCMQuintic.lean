module

public import BitGenusCMPiece
public import BitGenusCMOrdinary

@[expose] public section

/-! At every rational mark, a Frobenius-equivariant quintic
coordinate over the very same algebraic closure as the line. -/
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
open Polynomial
open scoped Polynomial

theorem quintic :
    ∃ (f : (Closure p)[X]) (y : Away r → Closure p), f.natDegree = 5 ∧
      (∀ z, y z ^ 2 = f.eval (P.line.x r z)) ∧
      (∀ z, y (affineFlip r z) = -y z) ∧
      (∀ z, affineFlip r z ≠ z → y z ≠ 0) ∧
      ∀ z, y (affineF r z) = y z ^ p := by
  obtain ⟨E⟩ := (thetaSet D J ord reg).order_exists (ramification D J ord reg) (root r)
  obtain ⟨u,v,w,nu,fu,nv,fv,nw,fw,uv,wu,wv⟩ := P.ordinary_three r
  obtain ⟨A⟩ := P.piece r E nu fu
  obtain ⟨B⟩ := P.piece r E nv fv
  have stable (z) : P.line.x r (affineF r z) = P.line.x r u ↔ P.line.x r z = P.line.x r u := by
    have h := P.line.x_frob r u
    rw [fu] at h
    rw [P.line.x_frob]
    exact (congrArg (frobenius (Closure p) p (P.line.x r z) = ·) h).to_iff.trans
      (frobenius (Closure p) p).injective.eq_iff
  have n := P.nonvanishing r E nw
  obtain ⟨y,odd,pow,sq⟩ := patch uv (P.x_flip r) stable A B fw wu wv n
  let g := branchPoly (P.roots r E)
  let d := g.eval (P.line.x r w)
  refine ⟨g * C d⁻¹,y,?_,?_,odd,?_,pow⟩
  · have e : d ≠ 0 := n
    rw [natDegree_mul_C (inv_ne_zero e),branch_degree]
  · intro z
    rw [eval_mul,eval_C,sq,div_eq_mul_inv]
  intro z nz h
  exact div_ne_zero (P.nonvanishing r E nz) n ((sq z).symm.trans (by rw [h];simp))

end Chart
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.Chart.quintic
