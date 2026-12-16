module

public import BitGenusCMMarkedNodes

@[expose] public section

/-! Counting rational points supplies three distinct ordinary fibres. -/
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
open BitGenusThetaSections BitGenusCurveDescent BitGenusTraceDynamics

theorem enough : 10 < Nat.card (Points (curve D J ord reg) 1) := by
  let C := curve D J ord reg
  obtain ⟨r,s,B,add,mul⟩ := roots R.large R.box
  have count : (Nat.card (Points C 1) : ℝ) = expected p r s :=
    actual R ord (rational D J ord reg) (start R J B add mul)
  have h : (10:ℝ) < Nat.card (Points C 1) := by linarith [B.point.1,B.large]
  exact_mod_cast h

namespace Chart
variable {D J ord reg} (P : Chart D J ord reg) (r : Mark (curve D J ord reg))

theorem avoid_two (x y : (curve D J ord reg).Point) :
    ∃ u : Away r, affineFlip r u ≠ u ∧ affineF r u = u ∧
      P.line.q u.val ≠ P.line.q x ∧ P.line.q u.val ≠ P.line.q y := by
  let C := curve D J ord reg
  let S := {w // C.invol w = w}
  have six : Nat.card S = 6 := ramification D J ord reg
  let : Finite S := (Nat.card_ne_zero.mp (by rw [six];decide)).2
  let g : S ⊕ Fin 4 → C.Point := Sum.elim Subtype.val ![x,C.invol x,y,C.invol y]
  by_contra bad
  have cover (w : Points C 1) : ∃ t, g t = w.val := by
    by_cases h : C.invol w.val = w.val
    · exact ⟨.inl ⟨w.val,h⟩,rfl⟩
    by_cases a : P.line.q w.val = P.line.q x
    · rcases (P.line.fibers _ _).mp a with e|e
      · exact ⟨.inr 0,e.symm⟩
      · exact ⟨.inr 1,e.symm⟩
    by_cases b : P.line.q w.val = P.line.q y
    · rcases (P.line.fibers _ _).mp b with e|e
      · exact ⟨.inr 2,e.symm⟩
      · exact ⟨.inr 3,e.symm⟩
    have ne : w.val ≠ r.point := fun e => h (by rw [e];exact r.branch)
    exact (bad ⟨⟨w.val,ne⟩,fun e => h (congrArg (fun u : Away r => u.val) e),
      Subtype.ext w.property,a,b⟩).elim
  choose j hj using cover
  have inj : Function.Injective j := fun u v h => Subtype.ext
    ((hj u).symm.trans ((congrArg g h).trans (hj v)))
  have le := Nat.card_le_card_of_injective j inj
  rw [Nat.card_sum,six,Nat.card_fin] at le
  exact (enough D J ord reg).not_ge le

theorem ordinary_three :
    ∃ u v w : Away r, affineFlip r u ≠ u ∧ affineF r u = u ∧
      affineFlip r v ≠ v ∧ affineF r v = v ∧ affineFlip r w ≠ w ∧ affineF r w = w ∧
      P.line.x r u ≠ P.line.x r v ∧ P.line.x r w ≠ P.line.x r u ∧ P.line.x r w ≠ P.line.x r v := by
  obtain ⟨u,nu,fu,_,_⟩ := P.avoid_two r r.point r.point
  obtain ⟨v,nv,fv,vu,_⟩ := P.avoid_two r u.val u.val
  obtain ⟨w,nw,fw,wu,wv⟩ := P.avoid_two r u.val v.val
  have diff (a b : Away r) (ne : P.line.q a.val ≠ P.line.q b.val) :
      P.line.x r a ≠ P.line.x r b := by
    intro h
    exact ne (by rw [← P.line.param_x r a,← P.line.param_x r b,h])
  exact ⟨u,v,w,nu,fu,nv,fv,nw,fw,diff _ _ vu.symm,diff _ _ wu,diff _ _ wv⟩

end Chart
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.Chart.ordinary_three
