module

public import BitYPublicDriveMerge
public import BitYProbeCountRetry

@[expose] public section

/-! An accounting inequality with separate coefficients on trial visits
and on child calls. No child is charged at the raw retry multiplicity. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Drive
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls)
open BitAuxiliaryPaidDrive (bill billedCandidate)
open BitAuxiliarySourceCursor (numericCharge)
open ReachedFloorCounterDraft (zeroCalls)
open BitYPre (lt_apply mod_apply)
open CommonField (flag)
variable {N tick raw alg cand i j : ℕ} {a b x y z ρ : T}
variable {own kid M h : ℕ} {on : Prop} {g v : T} {once : Pay (Result N Unit)}

def fees (own kid tick raw cand : ℕ) := raw*(own+tick)+cand*kid
def room (own kid tick raw alg cand : ℕ) := fees own kid tick raw cand+raw+alg+cand+tick+1
def overhead (N M : ℕ) := 2*price N + 1000*M.size+2000
def time (N M own kid raw cand : ℕ) := raw*(own+overhead N M)+cand*kid+50
def total (N own kid tick raw alg cand : ℕ) :=
  time N (room own kid tick raw alg cand) own kid raw cand + 42

def Runs (on : Prop) (once : Pay (Result N Unit)) (g : T) (own kid : ℕ) :=
  ∀ bits, ∃ y j, Call g (.bits bits) y j ∧ RBill (RResult N) (once bits) y ∧
    (on → j ≤ own+billedCandidate (once bits).2*kid ∧
      (once bits).1 ≤ own+billedCandidate (once bits).2*kid)

def Receipt (on : Prop) (raw : ℕ) (c ρ : T) (z : Bill (Out N)) (offset cost fee : ℕ) :=
  ∃ y j, Within c ρ y j ∧ RBill (ROut N) z y ∧ Limited raw z.2 ∧
    (on → offset+j≤cost ∧ z.1≤fee)

theorem next_room {c : Calls} (_hc : Small c 1)
    (m : room own kid tick (raw+1) (alg+1) (cand+1) ≤ M) :
    room own kid tick raw (alg+1-c.algebraic) (cand+1-c.candidates) ≤ M := by
  unfold room fees at *
  have a := Nat.mul_le_mul_right kid (Nat.sub_le (cand+1) c.candidates)
  rw [Nat.succ_mul raw] at m
  omega

theorem budget_step {c : Calls} (hc : Small c 1)
    (m : room own kid tick (raw+1) (alg+1) (cand+1) ≤ M) :
    own+c.candidates*kid+time N M own kid raw (cand+1-c.candidates)+overhead N M =
      time N M own kid (raw+1) (cand+1) ∧
    own+c.candidates*kid+tick+fees own kid tick raw (cand+1-c.candidates) =
      fees own kid tick (raw+1) (cand+1) ∧
    fees own kid tick (raw+1) (cand+1) ≤ M := by
  have b : (cand+1-c.candidates)*kid+c.candidates*kid=(cand+1)*kid := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (hc.2.2.trans (Nat.le_add_left 1 cand))]
  unfold room fees at m
  unfold time fees
  rw [Nat.succ_mul raw,Nat.succ_mul raw]
  rw [Nat.succ_mul raw] at m
  omega

def sub (a b : T) := T.app (.app subCode a) b
theorem sub_ok {p q : ℕ} (u : Within a ρ (num p) i) (w : Within b ρ (num q) j)
    (h : q≤1) : Within (sub a b) ρ (num (p-q)) (i+j+15*p.size+174) := by
  obtain ⟨_,hi,ei⟩ := u
  obtain ⟨_,hj,ej⟩ := w
  have sm : q.size≤1 := Nat.size_le_size h
  exact Within.mono (BitYArithmetic.sub_counted ei ej) (by omega)

def stepBill (tick alg cand : ℕ) (z : Bill (Result N Unit))
    (next : ℕ → ℕ → Pay (Out N)) : Bill (Out N) :=
  match z.2 with
  | none => (z.1+tick,none)
  | some (r,t) =>
    let c := numericCharge r
    if r.outcome.failedFlag then
      let v := next (alg+1-c.algebraic) (cand+1-c.candidates) t
      (z.1+tick+v.1,join c v.2)
    else (z.1+tick,some ((c,r.outcome),t))

theorem step (bits : List Bool) :
    bill tick once (raw+1) (alg+1) (cand+1) bits =
    stepBill tick alg cand (once bits) (bill tick once raw) := by
  rw [bill]
  rfl

end Drive
end BitYPublic
#print axioms BitYPublic.Drive.budget_step
