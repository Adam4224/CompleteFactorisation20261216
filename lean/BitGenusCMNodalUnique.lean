module

public import BitGenusCMNodal

@[expose] public section

/-! The vanishing conditions identify the line of the section.
Frobenius therefore acts on this line when the extra fibre is rational. -/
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

include E in
theorem through_unique {u : (thetaSet D J ord reg).S} (nu : (thetaSet D J ord reg).flip u ≠ u)
    {U V : Quartet (surface D J)} (hu : Through D J ord reg B u U)
    (hv : Through D J ord reg B u V) :
    ∃ c : κ D.place.V, ∀ z, quart D J ord reg V z = c * quart D J ord reg U z := by
  let T := thetaSet D J ord reg
  obtain ⟨v,ne,nv⟩ := off_branch D J ord reg {u,T.flip u} (by simp)
  have diff : B.q v ≠ B.q u := fun e => ne ((B.fibers _ _).mp e)
  obtain ⟨W,hw,_⟩ := nodal D J ord reg B E (Ne.symm nv)
  have sub : (net D J ord reg B).E ≤ spaceFour D J ord reg := fun _ h => h.1
  refine (net D J ord reg B).unique_seventh (seven D J ord reg) sub E.x
    (branch_inj D J ord reg B E) (a := u) (b := v)
    (quart_mem D J ord reg U) (quart_mem D J ord reg W)
    (fun i => (hu _).mpr (.inl (E.a i).property)) (fun i => (hw _).mpr (.inl (E.a i).property))
    ((hu _).mpr (.inr rfl)) ?_ ?_ (quart_mem D J ord reg V)
    (fun i => (hv _).mpr (.inl (E.a i).property)) ((hv _).mpr (.inr rfl))
  · exact fun e => ((hw _).mp e).elim nu (Ne.symm diff)
  · exact fun e => ((hu _).mp e).elim (Ne.symm nv) diff

theorem through_push {u : (thetaSet D J ord reg).S} (fu : (curve D J ord reg).F u = u)
    {U : Quartet (surface D J)} (hu : Through D J ord reg B u U) :
    Through D J ord reg B u (U.push (frobSim J D.choice)) := by
  let C := curve D J ord reg
  let T := thetaSet D J ord reg
  intro y
  obtain ⟨z,rfl⟩ := C.F.surjective y
  obtain ⟨w,hw,e⟩ := quart_power D J ord reg z.val
  have law : quart D J ord reg (U.push (frobSim J D.choice)) (C.F z) =
      w * quart D J ord reg U z ^ p := e U
  have fix : T.flip (C.F z) = C.F z ↔ T.flip z = z := by
    change C.invol (C.F z) = C.F z ↔ C.invol z = z
    rw [← C.comm,C.F.injective.eq_iff]
  have line : B.q (C.F z) = B.q u ↔ B.q z = B.q u := by
    rw [B.fibers u z]
    rw [B.fibers u (C.F z)]
    have e1 : C.F z = u ↔ z = u := (congrArg (C.F z = ·) fu.symm).to_iff.trans C.F.injective.eq_iff
    have e2 : C.F z = C.invol u ↔ z = C.invol u := by
      have h : C.F (C.invol u) = C.invol u := (C.comm u).trans (congrArg C.invol fu)
      exact (congrArg (C.F z = ·) h.symm).to_iff.trans C.F.injective.eq_iff
    exact or_congr e1 e2
  rw [law,mul_eq_zero,or_iff_right hw,pow_eq_zero_iff (Fact.out : p.Prime).ne_zero]
  exact (hu z).trans (or_congr fix.symm line.symm)

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.through_push
