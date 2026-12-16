module

public import BitYPublicRankCall
public import BitYPreLogic
public import BitYPreAdvance
public import BitYFlagMode

@[expose] public section

/-! The emitted raw point decision and counter increment. A failed
raw check leaves the entire input suffix unread. -/
noncomputable section
namespace BitYPublic.Transaction
open BitXCode BitYCost BitYPre
open BitXCode (index)
open BitYSparseCode (idx push)
open BitPublicPaidPivot
open BitPrivateBudgetedRank (Strip width floorUnitPrice)
open Floor.Strip (RStrip)
open AuxiliaryExecutedFrame (Mode)
open Mounted (RMode Child)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (atRank)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
variable {s : Strip} {m : Mode} {a b c x y z t u ρ : T} {i j k l n q r : ℕ}
open FifthRecursiveSourceTransaction (Result)
open Floor.Rank (decoded rep encode decode_fast price)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidPoint (extra)
variable {N rank W K : ℕ} {f g e : T} {bits : List Bool}

open BitYArithmetic (prime_counted gcd_counted gcdCost primePrice)
open BitPrivatePointInput (rawTest)
variable {v : ℕ×ℕ}
noncomputable def pointCode := YPrograms.code.BitAuxiliaryPaidPoint.point
noncomputable def pointBody := (T.right^[11]) pointCode
noncomputable def guard := pointBody.right.right
noncomputable def fallback := guard.right.right.left
noncomputable def reports := guard.right.right.right

def rawCharge (v : ℕ×ℕ) := primePrice v.2.size + gcdCost v.1 v.2 + 480

theorem raw (h : Within a ρ (encode v) i) :
    Within (.app YPrograms.code.BitPrivatePointInput.rawTest a) ρ (.bit (rawTest v))
      (i+rawCharge v) := by
  let env := push (encode v) YPrograms.code.BitPrivatePointInput.rawTest.right ρ
  have arg := idx 0 (.pair (num v.1) (num v.2)) (env:=env) rfl
  obtain ⟨ix,hx,ex⟩ := Within.app .lam arg Within.arg.left
  obtain ⟨iy,hy,ey⟩ := Within.app .lam arg Within.arg.right
  have prime := prime_counted ey
  have gcd := gcd_counted ex ey
  have test := eq_apply gcd (Within.literal (y:=num 1))
  have cmp := and_apply prime test
  have small : min (Nat.gcd v.1 v.2).size (1:ℕ).size ≤ 1 := min_le_right _ _
  exact (Within.app .lam h cmp).mono (by unfold rawCharge; omega)

theorem fallback_run (ρ : T) (bits : List Bool) (N : ℕ) :
    Bound fallback ρ bits (ret (BitAuxiliaryTrialCursor.failed N) bits) 300 := by
  have total := within_eval% (T.app fallback (.literal (.bits bits))) at ρ using []
  let reject : T := .pair (.pair .nil (.pair .nil (.pair .nil (.pair .nil .nil))))
    (.pair .nil (.pair (.pair (.tag 0) .nil) .nil))
  have total' : Within (.app fallback (.literal (.bits bits))) ρ
      (.pair (num 0) (.pair (.pair reject (.bits bits)) .nil)) 300 := total.mono (by omega)
  obtain ⟨_,_,_,w,h,l⟩ := recover total'
  exact ⟨_,_,_,_,w,h,⟨_,rfl,_,_,rfl,⟨⟨rfl,rfl,rfl,rfl,trivial⟩,rfl,⟨rfl,trivial⟩,trivial⟩,
    bool_bits bits⟩,l⟩

variable {ans : ℕ × Option (Result N Unit × List Bool)}

theorem guard_run (hit : Within (index 3) ρ (encode v) i)
    (yes : rawTest v = true → Bound reports ρ bits ans j) :
    Bound guard ρ bits (if rawTest v then ans else ret (BitAuxiliaryTrialCursor.failed N) bits)
      (i+j+rawCharge v+460) := by
  have dec := bool_eq_counted (raw hit) (Within.literal (y:=.bit true))
  cases eq : rawTest v with
  | false =>
    rw [eq] at dec
    obtain ⟨_,_,_,_,w,t,h,s⟩ := fallback_run ρ bits N
    exact ⟨_,_,_,_,Within.no (b:=reports) dec w,t,h,by omega⟩
  | true =>
    rw [eq] at dec
    obtain ⟨_,_,_,_,w,t,h,s⟩ := yes eq
    exact ⟨_,_,_,_,Within.yes (a:=fallback) dec w,t,h,by omega⟩

end BitYPublic.Transaction
#print axioms BitYPublic.Transaction.guard_run
