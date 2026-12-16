module

public import BitGenusCMCorrespondencePower
public import BitGenusThetaSign

@[expose] public section

/-! A branch equivalence transports the periodic groups with their
theta divisors and intertwines a positive power of Frobenius. -/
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


omit [Fact p.Prime] in
theorem square_intertwine {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G ≃+ H) (g : G ≃+ G) (h : H ≃+ H)
    (law : (∀ z, f (g z) = h (f z)) ∨ ∀ z, f (g z) = -h (f z)) (z : G) :
    f (g (g z)) = h (h (f z)) := by
  rcases law with e|e
  · rw [e,e]
  rw [e,e,map_neg,neg_neg]

structure PeriodicIso {D : Common R} {I J : Pairs p a b}
    {ord : ¬(p:ℤ) ∣ b} {reg : ¬∃d : ℤ, d^2 = deltaTwo p a b}
    (P : Chart D I ord reg) (Q : Chart D J ord reg) where
  e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S
  flip : ∀ x, e ((thetaSet D I ord reg).flip x) = (thetaSet D J ord reg).flip (e x)
  weighted : Weighted D I J ord reg e
  transfers : (thetaSet D I ord reg).Transfers (thetaSet D J ord reg) e
      (spaceFour D I ord reg) (spaceFour D J ord reg)
  iso : A I ≃+ A J
  pair : ∀ x y, iso ((thetaSet D I ord reg).sum (x,y)) = (thetaSet D J ord reg).sum (e x,e y)
  power : ∃ n : ℕ, 0 < n ∧ ∀ z, iso ((F I)^[n] z) = (F J)^[n] (iso z)

variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}
variable {e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S}

theorem periodic_iso (h : Related P.line.branches Q.line.branches) :
    Nonempty (PeriodicIso P Q) := by
  let T := thetaSet D I ord reg
  let V := thetaSet D J ord reg
  let C := curve D I ord reg
  let B := curve D J ord reg
  obtain ⟨e,corr,flip,wt⟩ := related_sections h
  have tr := wt.transfers
  let f := group_of_sections D J ord reg I e flip tr
  have pair (x y) : f (T.sum (x,y)) = V.sum (e x,e y) := T.carry_sum V e flip x y
  obtain ⟨n,hn,fe⟩ := projective_power corr
  refine ⟨e,flip,wt,tr,f,pair,n+n,by omega,fun z => ?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  apply square_intertwine f (actionPower I n) (actionPower J n)
  obtain ⟨r⟩ := mark D I ord reg
  let a : T.Branch := ⟨r.point,r.branch⟩
  let b : V.Branch := ⟨e a.val,(flip a.val).symm.trans (congrArg e a.property)⟩
  let : Finite (Two (A I)) := (Nat.card_ne_zero.mp (by
    rw [two_size I R ((Fact.out : p.Prime).odd_of_ne_two (by have := R.large; omega))];decide)).2
  apply T.uniform_sign a ((actionPower I n).trans f) (f.trans (actionPower J n))
  intro x
  have ar : C.F^[n] a.val = a.val := Function.iterate_fixed r.fixed n
  have br : B.F^[n] b.val = b.val := by
    have eq : Q.line.q (B.F^[n] b.val) = Q.line.q b.val :=
      (fe a.val).symm.trans (congrArg (fun z : C.Point => Q.line.q (e z)) ar)
    exact ((Q.line.fibers _ _).mp eq).elim id (fun h => h.trans b.property)
  have sx (y : T.S) : (actionPower I n) y.val = (C.F^[n] y).val :=
    (T.perm_iterate (rational D I ord reg).stable n y).symm
  have sy (y : V.S) : (actionPower J n) y.val = (B.F^[n] y).val :=
    (V.perm_iterate (rational D J ord reg).stable n y).symm
  have base (y : T.S) : f (T.based a y) = V.based b (e y) := by
    have v := pair y a.val
    rw [T.based_sum a,V.based_sum b] at v
    change f (T.based a y + (a.val.val-a.val.val)) = V.based b (e y) + (b.val.val-b.val.val) at v
    rwa [sub_self,sub_self,add_zero,add_zero] at v
  have j : actionPower I n (T.based a x) = T.based a (C.F^[n] x) := by
    rw [Theta.based,map_sub,sx,sx,ar];rfl
  have k : actionPower J n (f (T.based a x)) = V.based b (B.F^[n] (e x)) := by
    rw [base,Theta.based,map_sub,sy,sy,br];rfl
  change f (actionPower I n _) = actionPower J n (f _) ∨ f (actionPower I n _) = -actionPower J n (f _)
  rw [k,j]
  have yy := base (C.F^[n] x)
  rcases (Q.line.fibers _ _).mp (fe x) with h|h
  · exact .inl (yy.trans (congrArg (V.based b) h))
  exact .inr (yy.trans ((congrArg (V.based b) h).trans (V.based_flip b _)))

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.periodic_iso
