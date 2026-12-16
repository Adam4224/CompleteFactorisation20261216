module

public import BitGenusThetaBranchOrder
public import BitGenusThetaSlices

@[expose] public section

/-! The zero locus of a balanced product with an extra ordinary fibre. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {G : Type} [AddCommGroup G] (T : Theta G)

theorem ordinary_ne {u : T.S} (nu : T.flip u ≠ u) (v : T.Branch) : u ≠ v.val :=
  fun e => nu (e ▸ v.property)

namespace BranchOrder
variable {T} {r : T.Branch} (A : T.BranchOrder r)

theorem node_ne (i j : Fin 5) (ne : i ≠ j) : A.x i ≠ A.x j :=
  fun e => ne (A.inj (Subtype.ext e))

theorem mark_ne (i : Fin 5) : r.val ≠ A.x i :=
  fun e => A.away i (Subtype.ext e)

theorem locus {u : T.S} (nu : T.flip u ≠ u) (z : T.S) :
    (z.val ∈ T.axis (T.sum (r.val,A.x 0)) ∨ z.val ∈ T.axis (T.sum (A.x 1,A.x 2)) ∨
      z.val ∈ T.axis (T.sum (A.x 3,u)) ∨ z.val ∈ T.axis (T.sum (A.x 4,T.flip u))) ↔
    T.flip z = z ∨ T.orbit u z := by
  have h : T.flip (T.flip u) ≠ T.flip u := by rw [T.flip_flip];exact nu.symm
  have e (a : T.Branch) (b : T.S) (ne : b ≠ a.val) :
      z.val ∈ T.axis (T.sum (a.val,b)) ↔ z = a.val ∨ z = b :=
    T.minus_secant _ _ _ (by rw [a.property]; exact ne)
  have e1 := e r (A.x 0) (A.mark_ne _).symm
  have e2 := e (A.a 1) (A.x 2) (A.node_ne 2 1 (by decide))
  have e3 := e (A.a 3) u (T.ordinary_ne nu _)
  have e4 := e (A.a 4) (T.flip u) (T.ordinary_ne h _)
  rw [A.six]
  simp only [x,orbit] at *
  rw [e1,e2,e3,e4]
  tauto

end BranchOrder
end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.BranchOrder.locus
