module

public import BitGenusCMJointLifts
public import BitGenusCMExchangePhase

@[expose] public section

/-! The two embeddings give the same alternating phase pairing on division groups. -/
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
variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}
namespace PeriodicIso
variable (u : PeriodicIso P Q)

theorem shift_exists :
    ∃ δ : A I, ∀ z : (thetaSet D J ord reg).S,
      u.iso.symm z.val + δ = (u.e.symm z).val := by
  let T := thetaSet D J ord reg
  obtain ⟨x,hx⟩ := T.infinite.nonempty
  let r : T.S := ⟨x,hx⟩
  refine ⟨(u.e.symm r).val-u.iso.symm r.val,fun z => ?_⟩
  have b := u.diff (u.e.symm z) (u.e.symm r)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at b
  have h := u.iso.symm_apply_eq.mpr b.symm
  rw [map_sub] at h
  rw [← add_sub_assoc,add_sub_right_comm,h,sub_add_cancel]

theorem other_eval :
    ∃ t, Nonempty ((thetaSet D J ord reg).Evaluation (basePt D u.iso.symm)
      (spaceFour D J ord reg) (sampleTheta D I (otherPt D u.iso.symm) t)) := by
  obtain ⟨δ,law⟩ := u.shift_exists
  let g := basePt D u.iso.symm
  let t := representative D I (δ+offset D I ord)
  refine ⟨t,evaluation D I ord reg _ _ _ (fun x => u.iso.symm (g x)+δ) u.e.symm ?_ ?_ ?_ ?_⟩
  · intro x
    change (surface D I).proj ((otherPt D u.iso.symm x).val + t.val) = _
    rw [map_add,show (surface D I).proj t.val = _ from rep_proj D I (δ+offset D I ord),add_assoc,map_add (points D.choice I) (u.iso.symm (g x))]
    exact congrArg (· + points D.choice I (δ+offset D I ord)) x.property.2
  · intro x
    constructor
    · intro hx
      let z : (thetaSet D I ord reg).S := ⟨_,hx⟩
      have e := law (u.e z)
      rw [Equiv.symm_apply_apply] at e
      have b : (u.e z).val = g x := u.iso.symm.injective (add_right_cancel e)
      exact b ▸ (u.e z).property
    intro hx
    exact (law ⟨_,hx⟩).symm ▸ (u.e.symm ⟨_,hx⟩).property
  · intro x y e
    exact (congrArg (fun l => u.iso.symm l + δ) e).trans (law y)
  obtain ⟨w,h,k⟩ := u.weighted
  refine ⟨fun z => w (u.e.symm z),fun z => h _,fun f m => ?_⟩
  obtain ⟨F,t,l⟩ := k f m
  exact ⟨F,t,fun z => by simpa using l (u.e.symm z)⟩

theorem phase_pair (h k : joint D u.iso.symm) {n : ℕ} (hn : 0 < n)
    (ph : ∃ a, firstPt D u.iso.symm (n • h) = (surface D J).period a)
    (pk : ∃ a, firstPt D u.iso.symm (n • k) = (surface D J).period a)
    (rh : ∃ a, otherPt D u.iso.symm (n • h) = (surface D I).period a)
    (rk : ∃ a, otherPt D u.iso.symm (n • k) = (surface D I).period a) :
    rho D.place.V (otherPt D u.iso.symm (n • h)) (otherPt D u.iso.symm k) ^ 2 =
    rho D.place.V (firstPt D u.iso.symm (n • h)) (firstPt D u.iso.symm k) ^ 2 := by
  obtain ⟨s,⟨i⟩⟩ := u.other_eval
  obtain ⟨j⟩ := first_eval D ord reg u.iso.symm
  exact phase_exchange (section_system D J ord reg Q.line) (joint_surj D u.iso.symm)
    (rich D J ord reg) j i h k hn ph pk rh rk

end PeriodicIso
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.PeriodicIso.phase_pair
