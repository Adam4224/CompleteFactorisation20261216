module

public import BitYFlagGateBind

@[expose] public section

/-! Reached algebraic reports. Only a verified list requires child work.
The width hypothesis is inherited by the child debit and the candidate
indicator is unchanged on the selected arm. -/
noncomputable section
namespace BitYFlagGates
open BitXCode BitYCost BitYPublic
open BitXCode (index)
open BitYSparseCode (push idx)
open BitYPublic.Transaction (Bound Request bonus_run recover)
open BitYPrivate (RFactors)
open BitYFlagPaid (checks)
open BitPrivatePointInput (acceptTest)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedGateWiring (Report)
open BitAuxiliaryPaidDrive (Pay billedCandidate)
set_option maxRecDepth 34000
set_option maxHeartbeats 3900000
set_option autoImplicit false
variable {fee N prime y Y a b i j n L H M : ℕ} {x r s f g ρ z : T} {bits tail : List Bool}
variable {ans : ℕ × Option (Result N Unit × List Bool)}

open BitYFlagPaid (RReport)
open BitPrivatePointInput (reportedFactor)
open BitAuxiliaryPaidPoint (afterRat afterAlg)
open BitAuxiliaryPaidReport (report descend)
open BitAuxiliaryPaidDrive (bind)
open Floor.Rank (encode)
open BitYSparse (GoodReport)


structure Stage where
  p : Request
  v : ℕ × ℕ
  first : Report
  r : T
  u : T
  g : T
  f : T
  scope : T

namespace Stage
variable (d : Stage)

def reportPay := report d.p.rh d.p.grh d.p.fee d.p.N d.p.Y (d.p.alg d.v)
def children := descend d.p.y (d.p.N.size+1) d.p.bad d.p.child d.v

def result (s : Report) := BitAuxiliaryPaidDrive.map (d.children s) fun child =>
  let a := FifthRecursiveSourceExecution.sourceCommit d.p.N d.p.m.prime d.v d.first s child
  (⟨⟨none,true,true,!a.failedFlag⟩,(),a⟩ : Result d.p.N Unit)

def final (s : Report) :=
  afterAlg d.p.fee d.p.N d.p.m.prime d.p.Y (d.p.alg d.v) d.v d.first s d.children

def pass := bind d.reportPay d.final

def remaining :=
  afterRat d.p.fee d.p.N d.p.m.prime d.p.y d.p.Y (d.p.rat d.v) (d.p.alg d.v)
    d.v d.first d.reportPay d.children

noncomputable def start :=
  ratInput d.p.fee d.p.N d.p.m.prime d.p.y d.p.Y (d.p.rat d.v) (d.p.alg d.v)
    (encode d.v) d.r d.u d.g d.f d.scope

noncomputable def gate :=
  inside d.p.fee d.p.N d.p.m.prime d.p.y d.p.Y (d.p.rat d.v) (d.p.alg d.v)
    (encode d.v) d.r d.u d.g d.f d.scope

noncomputable def next (t : T) :=
  algOpen d.p.fee d.p.N d.p.m.prime d.p.y d.p.Y (d.p.rat d.v) (d.p.alg d.v)
    (encode d.v) d.r t d.u d.g d.f d.scope

def charge (H : ℕ) (ans : ℕ × Option (Result d.p.N Unit × List Bool)) :=
  billedCandidate ans.2*((d.p.N.size+1)*H)

def CommitAt (s : Report) (t : T) (bits : List Bool) (L H : ℕ) :=
  Bound aPass (push .nil aTest (d.next t)) bits (d.result s bits) (L+d.charge H (d.result s bits))

theorem algebraic_paid (s : Report) (t : T) (clean : s.gcdInput=none)
    (look : Lookup d.p.N t) (rep : RReport s t) (good : GoodReport (3*d.p.N.size+1) s)
    (w : (d.final s bits).1.size≤M)
    (ok : acceptTest d.p.Y (d.p.alg d.v) s.factors=true →
      (d.result s bits).1.size≤M → d.CommitAt s t bits L H) :
    Bound aCall (push t aCall d.gate) bits (d.final s bits)
      (L+overhead d.p.N d.p.fee M+250+d.charge H (d.final s bits)) := by
  have clear : reportedFactor d.p.N s=none := by unfold reportedFactor; rw [clean]
  cases check : acceptTest d.p.Y (d.p.alg d.v) s.factors with
  | false =>
    have no : d.final s bits=(d.p.fee+0,some (refused d.p.N,bits)) := by
      unfold final afterAlg
      rw [clear]
      simp only [check,Bool.false_eq_true,ite_false]
      rfl
    rw [no]
    have r : Bound algebraic (d.next t) bits (d.p.fee+0,some (refused d.p.N,bits))
        (overhead d.p.N d.p.fee 0) :=
      decline_alg look (decision good rep.1 check) _ _ _ _ _ _ _
    unfold next at r
    exact (call_alg r).mono (by unfold overhead; omega)
  | true =>
    have yes : d.final s bits=(d.p.fee+(d.result s bits).1,(d.result s bits).2) := by
      unfold final afterAlg
      rw [clear]
      simp only [check,ite_true]
      rfl
    rw [yes] at w ⊢
    have small := (Nat.size_le_size (Nat.le_add_left (d.result s bits).1 d.p.fee)).trans w
    have done := ok check small
    unfold CommitAt next algOpen at done
    have passed := call_alg (pass_alg look (decision good rep.1 check) small done)
    exact passed.mono (by unfold charge; dsimp only; omega)

end Stage

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.Stage.algebraic_paid
