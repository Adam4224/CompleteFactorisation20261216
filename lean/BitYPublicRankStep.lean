module

public import BitYPublicRankInput

@[expose] public section

/-! The decoder is charged on all ranks. Only a valid point uses
the two argument evaluators and the report/child callback. -/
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

namespace Request
variable (p : Request) {L C : ℕ}

noncomputable def visits (C : ℕ) (bits : List Bool) :=
  billedCandidate (p.answer bits).2 * ((p.N.size+1)*C)

noncomputable def Point (ρ : T) (bits : List Bool) (L C : ℕ) :=
  ∀ v, p.out.1 = some v →
    Bound atAlg (p.scope ρ v) bits (p.atPoint v bits) (L+p.visits C bits)

noncomputable def work (W K L : ℕ) (bits : List Bool) :=
  price decode_fast p.data + unitFee p.s + (floorUnitPrice p.s).size*(64*p.out.2.size+60) +
    p.argPrice W K + L + 15*(floorUnitPrice p.s*p.out.2).size +
    64*(p.selected bits).1.size+1400

theorem branch_run (coef : ∀ l : Fin (p.d+1), Call p.v (num l.val) (integer (p.F l)) K)
    (width : ∀ l, (p.F l).natAbs.size ≤ W)
    (rest : p.Point ρ bits L C) :
    Bound branches (p.next ρ) bits (p.selected bits)
      (p.argPrice W K+L+p.visits C bits+420) := by
  have arg := idx 0 (rep p.out) (env:=p.next ρ) rfl
  have head := Within.app .lam arg Within.arg.fst
  unfold selected argPrice
  unfold rep at head
  dsimp only [T.left] at head
  cases eq : p.out.1 with
  | none =>
    rw [eq] at head
    exact (none_branch head p.N bits).mono (by dsimp only; omega)
  | some v =>
    rw [eq] at head
    have t := p.args_run coef width ρ v (rest v eq)
    exact (some_branch head t).mono (by dsimp only; omega)

theorem run (coef : ∀ l : Fin (p.d+1), Call p.v (num l.val) (integer (p.F l)) K)
    (width : ∀ l, (p.F l).natAbs.size ≤ W)
    (rest : p.Point ρ bits L C) :
    Bound start (p.env ρ) bits (p.answer bits) (p.work W K L bits+p.visits C bits) := by
  have ev := p.decode_run ρ
  have arg := idx 0 (rep p.out) (env:=p.next ρ) rfl
  have tail := Within.app .lam arg Within.arg.snd
  have unit := unit_counted p.strip (idx 7 p.t (env:=p.next ρ) rfl)
  have price' := mul_apply unit (show Within _ _ (num p.out.2) _ from tail)
  have cost := bonus_run price' (p.branch_run coef width rest)
  have use : Bound afterDecode (p.next ρ) bits (p.answer bits) _ := cost
  exact (push_run ev use).mono (by unfold work; omega)

end Request
end BitYPublic.Transaction
#print axioms BitYPublic.Transaction.Request.run
