module

public import LateOpenedProbePayoff
public import PrintedDovetailRound
public import AdaptiveClassDraw

@[expose] public section

/-! The separating-table test is a proof-only payoff. The reached public
reader accepts any returned table and an early setup divisor completes
without invoking it. -/
noncomputable section
namespace RoughProbePayoffReader
open FairStoppedSuffix FairStoppedSuffix.Reader
open AdaptiveClassDraw (score)
open LateOpenedProbePayoff LateOpenedProbeMask NativeProbeRejectionTable
open MainInternalChildLoop (Outcome)
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

def advance {N : ℕ} {S : Type*} (setup : Reader (Outcome N S)) (next : S→Reader Bool) : Reader Bool :=
  setup.bind (fun result=>match result with
    | .failed => .done false
    | .factor _ _ => .done true
    | .row out => next out)

theorem advance_mean {N : ℕ} {S : Type*} (setup : Reader (Outcome N S)) (next : S→Reader Bool) :
    (advance setup next).mean score=setup.mean (fun result=>match result with
      | .failed => 0 | .factor _ _ => 1 | .row out => (next out).mean score) := by
  rw [advance,mean_bind]
  apply congrArg (setup.mean)
  funext result
  cases result <;> rfl

theorem advance_factor {N d : ℕ} {S : Type*} (proper : 1<d ∧ d<N ∧ d∣N)
    (next : S→Reader Bool) (bits : List Bool) :
    (advance (.done (.factor d proper)) next).read bits=some (true,bits) := rfl

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)] (D : Data k (u*v) n m)

def run (sample : Reader (Option D.Probes)) (after : D.Probes→Reader Bool) : Reader Bool :=
  match D.auxResult with
  | .failed => .done false
  | .factor _ _ => .done true
  | .row _ => sample.bind fun o=>o.elim (.done false) after

def value (after : D.Probes→Reader Bool) (t : D.Coins) : ℝ :=
  match D.auxResult with
  | .failed => 0
  | .factor _ _ => 1
  | .row _ => (LateUniformProbeFamily.run D.P t).elim 0 (fun out=>(after out).mean score)

theorem law (sample : Reader (Option D.Probes)) (after : D.Probes→Reader Bool)
    (uniform : ∀ f : Option D.Probes→ℝ,
      sample.mean f=PhysicalProbePayoff.average (fun t : D.Coins=>f (LateUniformProbeFamily.run D.P t))) :
    (run D sample after).mean score=PhysicalProbePayoff.average (value D after) := by
  letI : Nonempty D.Coins := D.live
  cases got : D.auxResult with
  | failed => simpa only [run,value,got,Reader.mean,score,Bool.false_eq_true,if_false,PhysicalProbePayoff.average] using
      (PrivateVirtualUniform.avg_const (A:=D.Coins) (0:ℝ)).symm
  | factor _ _ => simpa only [run,value,got,Reader.mean,score,if_true,PhysicalProbePayoff.average] using
      (PrivateVirtualUniform.avg_const (A:=D.Coins) (1:ℝ)).symm
  | row _ =>
    rw [run,got,mean_bind,uniform]
    apply congrArg PhysicalProbePayoff.average
    funext t
    rw [value,got]
    cases LateUniformProbeFamily.run D.P t <;> rfl

private theorem score_nonneg (t : Reader Bool) : 0≤t.mean score := by
  rw [←mean_const t 0]
  apply PrintedDovetailRound.mean_mono
  intro b
  cases b <;> norm_num [score]

theorem lower (sample : Reader (Option D.Probes)) (after : D.Probes→Reader Bool)
    (uniform : ∀ f : Option D.Probes→ℝ,
      sample.mean f=PhysicalProbePayoff.average (fun t : D.Coins=>f (LateUniformProbeFamily.run D.P t)))
    (α : ℝ) (le_one : α≤1)
    (continuation : ∀ forms (ret : D.auxResult=.row forms) (out : D.Probes)
      (good : LateUniformProbeFamily.Good D.P out),
      α*LateOpenedEpoch.factorMass (D.toTuple forms ret out good)≤(after out).mean score) :
    α*LateOpenedProbePayoff.mean D≤(run D sample after).mean score := by
  rw [law D sample after uniform]
  have point (t : D.Coins) : α*LateOpenedProbePayoff.payoff D t≤value D after t := by
    cases ret : D.auxResult with
    | failed =>
      change α*LateOpenedProbeMask.payoff D D.rowMass t≤value D after t
      rw [LateOpenedProbeMask.failedPayoff D D.rowMass ret t,value,ret,mul_zero]
    | factor d proper =>
      change α*LateOpenedProbeMask.payoff D D.rowMass t≤value D after t
      rw [LateOpenedProbeMask.factorPayoff D D.rowMass d proper ret t,value,ret,mul_one]
      exact le_one
    | row forms =>
      cases born : LateUniformProbeFamily.run D.P t with
      | none =>
        have bad : Bad (LateUniformProbeFamily.Good D.P) (LateUniformProbeFamily.run D.P t) := by
          intro possible
          obtain ⟨out,eq,_⟩ := possible
          rw [born] at eq
          cases eq
        rw [LateOpenedProbePayoff.rowBad D ret t bad,value,ret,born,mul_zero]
        exact le_rfl
      | some out =>
        by_cases good : LateUniformProbeFamily.Good D.P out
        · rw [LateOpenedProbePayoff.rowGood D ret t out good born,value,ret,born]
          exact continuation forms ret out good
        · have bad : Bad (LateUniformProbeFamily.Good D.P) (LateUniformProbeFamily.run D.P t) :=
            born.symm ▸ (bad_some (LateUniformProbeFamily.Good D.P) out).mpr good
          rw [LateOpenedProbePayoff.rowBad D ret t bad,value,ret,born,mul_zero]
          exact score_nonneg (after out)
  have paid := PrivateVirtualUniform.avg_mono point
  change α*PhysicalProbePayoff.average (LateOpenedProbePayoff.payoff D)≤_
  unfold PhysicalProbePayoff.average
  rw [←mul_div_assoc,Finset.mul_sum]
  exact paid

theorem floor (sample : Reader (Option D.Probes)) (after : D.Probes→Reader Bool)
    (uniform : ∀ f : Option D.Probes→ℝ,
      sample.mean f=PhysicalProbePayoff.average (fun t : D.Coins=>f (LateUniformProbeFamily.run D.P t)))
    (α : ℝ) (nonneg : 0≤α) (le_one : α≤1) (use : D.usable)
    (price : LateOpenedProbePayoff.ProbePrice D) (rate : LateOpenedProbePayoff.TupleRate D)
    (continuation : ∀ forms (ret : D.auxResult=.row forms) (out : D.Probes)
      (good : LateUniformProbeFamily.Good D.P out),
      α*LateOpenedEpoch.factorMass (D.toTuple forms ret out good)≤(after out).mean score) :
    α*LateOpenedProbeMask.netFloor (u*v)≤(run D sample after).mean score :=
  (mul_le_mul_of_nonneg_left (LateOpenedProbePayoff.usableFloor D use price rate) nonneg).trans
    (RoughProbePayoffReader.lower D sample after uniform α le_one continuation)

end RoughProbePayoffReader

set_option linter.hashCommand false in
#print axioms RoughProbePayoffReader.advance_factor
set_option linter.hashCommand false in
#print axioms RoughProbePayoffReader.lower
set_option linter.hashCommand false in
#print axioms RoughProbePayoffReader.floor
