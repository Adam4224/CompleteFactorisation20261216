module

public import BitYFlagSlope

@[expose] public section

/-! Resolve the compiled tag eliminators for both source and internal
modes. Source mode computes the slope by modular inversion. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

variable {x z u : T} {m : Mode}

theorem tag {b : ℕ} (e : x.left=.tag b) {A ρ : T} {i : ℕ} (h : Within A ρ x i) :
    Within (.fst A) ρ (.tag b) (i+1) := e ▸ h.fst

theorem prime (hx : RMode m x) (h : Within A ρ x i) :
    Within (.app YPrograms.code.AuxiliaryExecutedFrame.Mode.prime A) ρ (num m.prime) (i+300) := by
  cases m with
  | source p =>
    have a := within_eval% (T.app YPrograms.code.AuxiliaryExecutedFrame.Mode.prime A) at ρ using
      [h,tag (show x.left=.tag 0 from hx.1)]
    change Within _ _ (num p) _
    rw [←show x.right.left=num p from hx.2.1] -- value of the selected arm
    exact a.mono (by omega)
  | internal q s =>
    have a := within_eval% (T.app YPrograms.code.AuxiliaryExecutedFrame.Mode.prime A) at ρ using
      [h,tag (show x.left=.tag 1 from hx.1)]
    change Within _ _ (num q) _
    rw [←show x.right.left=num q from hx.2.1]
    exact a.mono (by omega)

def source : T :=
  .app (.app (chooseMul (index 0)) (.app (.app zmodNatCastCode (index 0)) (index 2)))
    (.app (.app zmodInvCode (index 0)) (.app (.app zmodNatCastCode (index 0)) (index 3)))

def price (p q r : ℕ) :=
  30*p.size+residueBasicCost p.size+residueInvCost p.size+
    (r.size+q.size)*(159*p.size+192)+500

theorem source_run (pos : 0<p) {ρ : T} {a b c : ℕ}
    (hp : Within (index 0) ρ (num p) a)
    (hq : Within (index 3) ρ (num q) b)
    (hr : Within (index 2) ρ (num r) c) :
    Within source ρ (residue p ((r:ZMod p)*(q:ZMod p)⁻¹)) (5*a+b+c+price p q r) := by
  have e := selected pos hp (residue_cast_counted pos hp hr)
    (mod_inv_counted pos hp (residue_cast_counted pos hp hq))
  have h := BitYArithmetic.divCost_le (le_refl q.size) (le_refl p.size)
  have l := BitYArithmetic.divCost_le (le_refl r.size) (le_refl p.size)
  exact e.mono (by unfold price; rw [Nat.add_mul]; omega)

theorem slope (hx : RMode m x) (pos : 0 < m.prime)
    (hq : Within A ρ (num q) i) (hr : Within B ρ (num r) j) (h : Within P ρ x k) :
    Within (.app (.app (.app YPrograms.code.LateAuxiliaryFloorRank.residue A) B) P) ρ
      (residue m.prime (LateAuxiliaryFloorRank.residue q r m))
      (i+j+k+price m.prime q r+500) := by
  cases m with
  | source p =>
    have f {ρ : T} {a b c : ℕ}
        (hp : Within (index 0) ρ x.right.left a)
        (hq : Within (index 3) ρ (num q) b)
        (hr : Within (index 2) ρ (num r) c) :
        Within source ρ (residue p ((r:ZMod p)*(q:ZMod p)⁻¹)) (5*a+b+c+price p q r) := by
      rw [show x.right.left=num p from hx.2.1] at hp
      exact source_run pos hp hq hr
    have a := within_eval% (T.app (.app (.app YPrograms.code.LateAuxiliaryFloorRank.residue A) B) P)
      at ρ using [hq,hr,h,tag (show x.left=.tag 0 from hx.1),f]
    change Within _ _ (residue p ((r:ZMod p)*(q:ZMod p)⁻¹)) (i+j+k+price p q r+500)
    exact a.mono (by omega)
  | internal p s =>
    have a := within_eval% (T.app (.app (.app YPrograms.code.LateAuxiliaryFloorRank.residue A) B) P)
      at ρ using [hq,hr,h,tag (show x.left=.tag 1 from hx.1)]
    change Within _ _ (residue p s) (i+j+k+price p q r+500)
    rw [←show x.right.right.left=residue p s from hx.2.2.1]
    exact a.mono (by omega)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.slope
