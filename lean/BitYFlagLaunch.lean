module

public import BitYFlagBind

@[expose] public section

/-! The actual emitted fifteen-argument application, through the
construction of its retry closure. -/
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

variable {C : Context} {R : Frame} {m : Mode} {t u g : T}

noncomputable def launchCost (C : Context) (R : Frame) (m : Mode) :=
  let s := strip C R m
  debit C R m + (15*(count s).1.size+38*digits s+300) + 350

noncomputable def scope (C : Context) (R : Frame) (t u g : T) (bits : List Bool) (ρ : T) :=
  env C R u g (.pair (input C t u g bits) ρ)

theorem launch (C : Context) (hr : RFrame R t) (hm : RMode m u)
    (pos : 0 < m.prime) (g : T) (bits : List Bool) (ρ : T) :
    Within (one entry) (.pair (input C t u g bits) ρ)
      (saved (strip C R m) (scope C R t u g bits ρ)) (launchCost C R m) := by
  let e := T.pair (input C t u g bits) ρ
  have a : Within .arg e (input C t u g bits) 2 := .arg
  have M := a.left.right.right.right.left.fst
  have Y := a.left.right.right.right.left.snd.fst
  have d := a.right.left.fst
  have r := a.right.left.snd.snd.fst
  rw [show C.t.left=num C.S.height from C.sched.1] at M
  rw [show C.t.right.left=num C.S.base from C.sched.2.1] at Y
  rw [show t.left=num R.width from hr.1] at d
  rw [show t.right.right.left=num R.child from hr.2.2.1] at r
  have b := population (C:=C) (R:=R) hm pos (bind_run (strip C R m) (env C R u g e))
  exact (Within.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .lam .literal .lam) .literal .lam) a.left.left .lam) a.left.right.right.left .lam) M .lam) d .lam) Y .lam) r .lam) a.right.right.left .lam) a.left.right.right.right.right.left .lam) a.left.right.right.right.right.right.left .lam) a.left.right.right.right.right.right.right.left .lam) a.left.right.right.right.right.right.right.right.left .lam) a.left.right.right.right.right.right.right.right.right.left .lam)
    a.right.right.right.left b).mono (by dsimp only [launchCost]; omega)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.launch
