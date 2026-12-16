module

public import BitYPublicRaw

@[expose] public section

/-! Price the installed point wrapper through its first decision. Both
reports and the descent continuation are captured explicitly. Only a
successful raw check needs an execution bound for the subsequent bind. -/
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

open BitPrivatePointInput (rawTest)
open BitAuxiliaryPaidReport (report descend)
open BitAuxiliaryPaidPoint (afterRat)
open BitAuxiliaryPaidDrive (bind)
noncomputable def reportCode := YPrograms.code.BitAuxiliaryPaidReport.report
noncomputable def childCode := YPrograms.code.BitAuxiliaryPaidReport.descend

noncomputable def closure (xs : List T) (p env : T) :=
  T.pair ((T.right^[xs.length+1]) p) (Arguments.put xs p env)

namespace Request
variable (p : Request) {v : ℕ×ℕ} {L C : ℕ}

noncomputable def lazyReport (y a : ℕ) (e : T) :=
  closure [.nil,.nil,num p.fee,num p.N,num y,num a] reportCode e

noncomputable def lazyChild (v : ℕ×ℕ) (e : T) :=
  closure [num p.N,num p.y,num (p.N.size+1),integer p.bad,p.g,encode v] childCode e

noncomputable def context (ρ : T) (v : ℕ×ℕ) :=
  let e := p.scope ρ v
  Arguments.put [num p.fee,num p.N,num p.m.prime,num p.y,num p.Y,num (p.rat v),
    num (p.alg v),encode v,p.lazyReport p.y (p.rat v) e,p.lazyReport p.Y (p.alg v) e,
    p.lazyChild v e] pointCode e

noncomputable def stage (v : ℕ×ℕ) :=
  bind (report p.rh p.grh p.fee p.N p.y (p.rat v))
    (fun rat => afterRat p.fee p.N p.m.prime p.y p.Y (p.rat v) (p.alg v) v rat
      (report p.rh p.grh p.fee p.N p.Y (p.alg v))
      (descend p.y (p.N.size+1) p.bad p.child v))

noncomputable def front (v : ℕ×ℕ) (bits : List Bool) :=
  rawCharge v + 15*p.fee.size + 64*(p.atPoint v bits).1.size +
    38*p.N.size + 15*p.N.size.size + 2300

theorem decision (rest : rawTest v = true →
    Bound reports (p.context ρ v) bits (p.stage v bits) L) :
    Bound pointBody (p.context ρ v) bits (p.atPoint v bits)
      (rawCharge v+15*p.fee.size+64*(p.atPoint v bits).1.size+L+620) := by
  let e := p.context ρ v
  let ans := if rawTest v then p.stage v bits else ret (BitAuxiliaryTrialCursor.failed p.N) bits
  have t := guard_run (idx 3 (encode v) (env:=e) rfl) rest
  have pay := bonus_run (idx 10 (num p.fee) (env:=e) rfl) t
  have eq : p.atPoint v bits = (p.fee+ans.1,ans.2) := by
    unfold ans at *
    unfold atPoint BitAuxiliaryPaidPoint.point extra
    by_cases h : rawTest v = true
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
  rw [eq]
  have h := Nat.size_le_size (Nat.le_add_left ans.1 p.fee)
  exact pay.mono (by dsimp only; unfold ans at *; omega)

theorem invoke (rest : rawTest v = true →
    Bound reports (p.context ρ v) bits (p.stage v bits) L) :
    Bound atAlg (p.scope ρ v) bits (p.atPoint v bits) (p.front v bits+L) := by
  let e := p.scope ρ v
  have fee := idx 14 (num p.fee) (env:=e) rfl
  have n := idx 13 (num p.N) (env:=e) rfl
  have prime := BitYFlagLaunch.prime p.mode (idx 9 p.u (env:=e) rfl)
  have y := idx 12 (num p.y) (env:=e) rfl
  have z := idx 11 (num p.Y) (env:=e) rfl
  have a := idx 1 (num (p.rat v)) (env:=e) rfl
  have b := idx 0 (num (p.alg v)) (env:=e) rfl
  have x := idx 2 (encode v) (env:=e) rfl
  have bad := idx 6 (integer p.bad) (env:=e) rfl
  have child := idx 5 p.g (env:=e) rfl
  have fuel := add_apply (size_apply n) (Within.literal (y:=num 1))
  have rat : Within atAlg.right.left.right.left.right.right e
      (p.lazyReport p.y (p.rat v) e) 150 :=
    (Within.app (.app (.app (.app (.app (.app .lam .literal .lam) .literal .lam)
      fee .lam) n .lam) y .lam) a .lam).mono (by omega)
  have alg : Within atAlg.right.left.right.right e
      (p.lazyReport p.Y (p.alg v) e) 150 :=
    (Within.app (.app (.app (.app (.app (.app .lam .literal .lam) .literal .lam)
      fee .lam) n .lam) z .lam) b .lam).mono (by omega)
  have kids : Within atAlg.right.right e (p.lazyChild v e)
      (38*p.N.size+15*p.N.size.size+250) :=
    (Within.app (.app (.app (.app (.app (.app .lam n .lam) y .lam) fuel .lam)
      bad .lam) child .lam) x .lam).mono (by have h : (1:ℕ).size=1 := rfl; omega)
  obtain ⟨_,_,_,_,w,h,r,le⟩ := p.decision rest
  refine ⟨_,_,_,_,Within.app (.app (.app (.app (.app (.app (.app (.app (.app (.app
    (.app .lam fee .lam) n .lam) prime .lam) y .lam) z .lam) a .lam) b .lam) x .lam)
    rat .lam) alg .lam) kids w,h,r,?_⟩
  unfold front
  omega

theorem point (rest : ∀ v, p.out.1=some v → rawTest v = true →
      Bound reports (p.context ρ v) bits (p.stage v bits) (L+p.visits C bits))
    (lim : ∀ v, p.out.1=some v → p.front v bits ≤ i) :
    p.Point ρ bits (i+L) C := by
  intro v h
  exact (p.invoke (rest v h)).mono (by have := lim v h; omega)

end Request
end BitYPublic.Transaction
#print axioms BitYPublic.Transaction.Request.point
