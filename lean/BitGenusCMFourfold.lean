module

public import BitGenusCMGeometry

@[expose] public section

/-! Fourfold addition controls the degree of a pullback along the difference of Frobenius and the identity. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

namespace Normalized
variable (N : L.Normalized O)


open Projective
variable {N}
namespace Frame
variable (T : N.Frame)

variable {q : ℕ} {s : Q L →+ Q L} (P : T.model.Power s q)
  (hP : ∀ i, Form q (fun X => P.F X i))
include P hP

theorem firstPair (i j : M) :
    Rep N.coord (q+q+(1+1)) (fun x => N.coord (s x+x) i * N.coord (s x-x) j) := by
  refine ⟨_,T.regular.column (A := P.F) (B := id) hP (fun k => Form.coord k) i j,fun x => ?_⟩
  rw [P.law,id_eq,T.regular.formula]

theorem fourPair (i j k l : M) :
    Rep N.coord (4*(q+3)) (fun x =>
      N.coord (s x+3 • x) i * N.coord (s x-x) j * N.coord (s x-x) k * N.coord (s x-x) l) := by
  have h (x : Q L) : N.coord (s x+3 • x) i * N.coord (s x-x) j =
      T.form (N.coord (s x+x)) (N.coord (x+x)) i j := by
    rw [T.form_eval,show s x+x+(x+x) = s x+3 • x by abel,show s x+x-(x+x) = s x-x by abel]
  simp_rw [h,form,Finset.sum_mul]
  rw [show 4*(q+3) = (q+q+(1+1))+(q+q+(1+1))+(4+4) by omega]
  refine Rep.sum _ fun a => Rep.sum _ fun b => ?_
  have u := T.firstPair P hP (i - L.rep a) k
  have v := T.firstPair P hP (j + L.rep a) l
  have w := (T.doubleRep (i - L.rep b)).mul (T.doubleRep (-j + L.rep b))
  convert (((u.mul v).scalar (T.coeff i j a b)).mul w) using 1
  funext x
  unfold quad
  ring
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.fourPair
