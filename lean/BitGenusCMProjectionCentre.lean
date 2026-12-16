module

public import BitGenusCMRestrictedPair
public import BitGenusThetaSecants

@[expose] public section

/-! A rational centre off the six branch points for secant projection. -/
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

open BitGenusTraceDynamics

theorem centre : ∃ x : (thetaSet D J ord reg).S,
    F J x.val = x.val ∧ x ≠ (thetaSet D J ord reg).flip x := by
  let C := curve D J ord reg
  obtain ⟨r,s,B,add,mul⟩ := roots R.large R.box
  have count : (Nat.card (Points C 1) : ℝ) = expected p r s :=
    actual R ord (rational D J ord reg) (start R J B add mul)
  have big : 6 < Nat.card (Points C 1) := by
    have h : (6:ℝ) < Nat.card (Points C 1) := by linarith [B.point.1,B.large]
    exact_mod_cast h
  have six : Nat.card {x // C.invol x = x} = 6 := ramification D J ord reg
  let : Finite {x // C.invol x = x} := (Nat.card_ne_zero.mp (by rw [six]; decide)).2
  by_contra! bad
  let j : Points C 1 → {x // C.invol x = x} := fun x =>
    ⟨x.val,(bad x.val (congrArg (fun y : (thetaSet D J ord reg).S => y.val)
      (show C.F x.val = x.val from x.property))).symm⟩
  have le := Nat.card_le_card_of_injective j (fun _ _ e =>
    Subtype.ext (congrArg (fun z : {x // C.invol x = x} => z.val) e))
  omega

theorem anchors : ∃ x y : (thetaSet D J ord reg).S,
    F J x.val = x.val ∧ F J y.val = y.val ∧ x ≠ (thetaSet D J ord reg).flip x ∧
      ¬ (thetaSet D J ord reg).orbit x y := by
  obtain ⟨x,hx,nx⟩ := centre D J ord reg
  obtain ⟨m⟩ := mark D J ord reg
  let T := thetaSet D J ord reg
  let y : T.S := m.point
  have hy : T.flip y = y := m.branch
  refine ⟨x,y,hx,congrArg (fun z : T.S => z.val) m.fixed,nx,?_⟩
  rintro (h|h)
  · change y = x at h
    rw [h] at hy
    exact nx hy.symm
  · change y = T.flip x at h
    rw [h,T.flip_flip] at hy
    exact nx hy

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.anchors
