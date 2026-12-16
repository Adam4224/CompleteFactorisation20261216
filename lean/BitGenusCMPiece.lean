module

public import BitGenusCMMarkedNodes
public import BitGenusThetaYPiece

@[expose] public section

/-! On the complement of any ordinary rational fibre the quotient
satisfies the quintic equation up to a nonzero scalar. -/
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

theorem piece {u : Away r} (nu : affineFlip r u ≠ u) (fu : affineF r u = u) :
    Nonempty (Piece p (P.line.x r) (affineFlip r) (affineF r) (residueEmbedding D)
      (branchPoly (P.roots r E)) (P.line.x r u)) := by
  let T := thetaSet D J ord reg
  have n : T.flip (pt r u) ≠ pt r u := fun e => nu (Subtype.ext e)
  have f : (curve D J ord reg).F (pt r u) = pt r u := congrArg (fun w : Away r => w.val) fu
  obtain ⟨U,hU,c,hc,sq⟩ := nodal D J ord reg P.line E n
  let t := T.sum ((root r).val,pt r u)
  let q := fun z : Away r => quotientY D J ord reg U t (pt r z)
  obtain ⟨w,law⟩ := quotient_power D J ord reg P.line E n f hU (col_fixed r fu)
  refine piece_of_quotient (q := q) (P.x_flip r) ?_
    (fun z => quotient_flip D J ord reg P.line E hU t (pt r z))
    ⟨w,fun z => law (pt r z)⟩ ?_
  · intro z
    have e : frobenius (Closure p) p (P.line.x r u) = P.line.x r u :=
      (P.line.x_frob r u).symm.trans (congrArg (P.line.x r) fu)
    rw [P.line.x_frob]
    exact (congrArg (frobenius (Closure p) p (P.line.x r z) - ·) e.symm).trans
      (map_sub (frobenius (Closure p) p) _ _).symm
  obtain ⟨b₀,h⟩ := P.finite_mark r
  obtain ⟨L⟩ := P.data.frame b₀
  let X := node r E
  obtain ⟨d,hd,den⟩ := P.first r h L u
  obtain ⟨s,hs,one⟩ := P.first r h L (X 0)
  obtain ⟨g,hg,two⟩ := P.second r h L (X 1) (X 2) ((P.distinct r E).ne (by decide : (1:Fin 5) ≠ 2))
  obtain ⟨m,hm,three⟩ := P.second r h L (X 3) u (P.ordinary r E nu 3)
  have diff : P.line.x r (X 4) ≠ P.line.x r (affineFlip r u) := by
    rw [P.x_flip];exact P.ordinary r E nu 4
  obtain ⟨l,hl,four⟩ := P.second r h L (X 4) (affineFlip r u) diff
  refine ⟨c*s*g*m*l/d^4,div_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hc hs) hg) hm) hl) (pow_ne_zero _ hd),fun z hz => ?_⟩
  have sqz : quart D J ord reg U (pt r z) ^ 2 =
      c * (chord D J ord reg (root r).val (pt r (X 0)) (pt r z) *
        chord D J ord reg (pt r (X 1)) (pt r (X 2)) (pt r z) *
        chord D J ord reg (pt r (X 3)) (pt r u) (pt r z) *
        chord D J ord reg (pt r (X 4)) (pt r (affineFlip r u)) (pt r z)) := sq (pt r z)
  rw [one,two,three,four,P.x_flip] at sqz
  have qz : q z = quart D J ord reg U (pt r z) /
      chord D J ord reg (root r).val (pt r u) (pt r z) ^ 2 := rfl
  rw [qz,den]
  exact piece_square (a := P.roots r E) hd (L.scale _ _ (P.affine r h z)).1 hz sqz

end Chart
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.Chart.piece
