module

public import BitYSlotRows
public import BitYGuardedCapture

@[expose] public section

/-! Identify the slot closure in the certified program and charge the
application of all its arguments, including the initial count record. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 9800000
variable {n B : ℕ} {ρ d g a p w x : T}

noncomputable def mounted : T :=
  let body := YPrograms.code.BitYGuarded.run.right.right.right.right.right.right.right
  let onClass := body.right.left.right.right.right.right
  let guardBody := onClass.right.left.right
  guardBody.right.left.right.left.right.left.right.right.right

noncomputable def live : T :=
  let ctl := mounted.right.left.right.left.right.left.right.left.right.left.right.left.right.left.right.left.right.left.right.right.right.right.right.right.right.right
  let recFn := ctl.right.left.right.left.right.left.right.right
  let main := recFn.right.left.right.left.right.left.right.left.right.right.right.right.right.right.right.right.right
  let pos := main.right.left.right.right.right.right.right.right.right
  pos.right.right.left.right

def finish : T := ((pairCode.app ((T.arg.mk T.nil.literal).lam.app
  ((pairCode.app ((index 0).fst.lam.app (index 3))).app (index 1)))).app (index 0))

def initial (ρ : T) := T.pair (.pair (num 0).literal ρ) (.pair (num 0) (.pair (num 0) .nil))

noncomputable def launch (u : T) :=
  (((((((((curry 8 (ctrl zero (positive u))).app (index 8)).app (index 7)).app (index 6)).app
    (index 1)).app (index 5)).app (num 0).literal).app YPrograms.code.MainPrivateScreenScan.zeroCounts).app
    finish.lam.lam).app (T.arg.snd.lam.app (index 3))

theorem emitted : mounted = launch live := rfl

theorem empty (ρ : T) :
    Within YPrograms.code.MainPrivateScreenScan.zeroCounts ρ (initial ρ) 60 := by
  have h := within_eval% YPrograms.code.MainPrivateScreenScan.zeroCounts at ρ using []
  exact h.mono (by decide)

theorem close (ρ x w : T) : Finish (.pair finish.lam ρ) x w 100 := by
  let e := push w finish (push x finish.lam ρ)
  have h := within_eval% finish at e using []
  exact ⟨_,_,1,_,Call.body .lam,Call.body h,by decide⟩

noncomputable def startEnv (ρ d g a p : T) (n : ℕ) :=
  args zero (positive live) d g a p n (num 0) (initial ρ) (.pair finish.lam ρ) ρ

def Needed (ρ d g a p : T) (n : ℕ) (w : T) (B : ℕ) :=
  let e := startEnv ρ d g a p n
  Run zero (positive live) (ctx zero (positive live) d g a p e) (capture n e)
    n (num 0) (initial ρ) (.pair finish.lam ρ) w B

theorem paid (h8 : Within (index 8) ρ d 18) (h7 : Within (index 7) ρ g 16)
    (h6 : Within (index 6) ρ a 14) (h1 : Within (index 1) ρ p 4)
    (h5 : Within (index 5) ρ (num n) 12) (h3 : Within (index 3) ρ (.pair x w) 8)
    (h : Needed ρ d g a p n w B) :
    ∃ v, Within mounted ρ v (B+15*n.size+450) := by
  rw [emitted]
  obtain ⟨v,y,i,j,r,t,le⟩ := invoke zero (positive live) d g a p n (num 0)
    (initial ρ) (.pair finish.lam ρ) ρ h
  have bits := Within.app .lam h3 Within.arg.right
  have go : Within (launch live) ρ y _ :=
    t.run (.app (.app (.app (.app (.app (.app (.app (.app .lam h8 .lam) h7 .lam)
      h6 .lam) h1 .lam) h5 .lam) .literal .lam) (empty ρ) .lam) .lam r) bits
  exact ⟨y,go.mono (by omega)⟩
end
end BitYSlotControl
#print axioms BitYSlotControl.paid
