module

public import BitYSourcePrimes
public import BitPrivateFramePrice

@[expose] public section

/-! Private source quotas. Only the two optional charges, the outcome
and the unread suffix need to cross a trial boundary. The caller never
observes the aggregate counters returned by drive. -/
namespace BitYSource.Frame
open BitXCode BitYCost BitYPublic
open BitYSetup.Field (OutcomeR)
open BitYProbeCount (frame)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateFrameInput (drive charge)
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
noncomputable section

variable {N raw alg cand i j k W R A C : ℕ}
  {p ρ b c x y g : T} {on : Prop} {bits : List Bool}
  {once : Input (Result N Unit)}

abbrev Event (N : ℕ) := Option (Result N Unit × List Bool)

def retain (v : Event N) (x : T) : Prop :=
  match v with
  | none => x=.nil
  | some (z,t) => ∃ u, x=.pair (num (charge z).algebraic)
      (.pair (num (charge z).candidates) (yes u (.bits t))) ∧ OutcomeR N RWord z.outcome u

def expense (A C : ℕ) : Event N → ℕ
  | none => A+C
  | some (z,_) => (charge z).algebraic*A + (charge z).candidates*C

def Runs (on : Prop) (once : Input (Result N Unit)) (g : T) (R A C : ℕ) :=
  ∀ bits, ∃ x i, Call g (.bits bits) x i ∧ retain (once bits) x ∧
    (on → i≤R+expense A C (once bits))

def ResultBound (on : Prop) (p ρ : T) (u : reply N Word) (k : ℕ) :=
  ∃ x i, Within p ρ x i ∧ RReply N RWord u x ∧ (on → i≤k)

def run (once : Input (Result N Unit)) (raw alg cand : ℕ) : Input (Outcome N Word) :=
  transform (drive once raw alg cand) Prod.snd

def next (once : Input (Result N Unit)) (raw alg cand : ℕ) : Event N → reply N Word
  | none => none
  | some (z,t) =>
    if z.outcome.failedFlag then
      run once raw (alg+1-(charge z).algebraic) (cand+1-(charge z).candidates) t
    else some (z.outcome,t)

theorem again (once : Input (Result N Unit)) (raw alg cand : ℕ) (bits : List Bool) :
    run once (raw+1) (alg+1) (cand+1) bits = next once raw alg cand (once bits) := by
  simp only [run,drive,transform,thenRead,ret]
  rcases once bits with _|⟨z,t⟩
  · rfl
  by_cases failed : z.outcome.failedFlag=true
  · simp only [next,failed,ite_true,run,transform,thenRead,ret]
    cases drive once raw _ _ t with
    | none => rfl
    | some v => rcases v with ⟨⟨_,_⟩,_⟩; rfl
  · simp only [next,failed,Bool.false_eq_true,ite_false]
    rfl

theorem cost_le (z : Result N Unit) :
    (charge z).algebraic≤1 ∧ (charge z).candidates≤1 := by
  have flag (b : Bool) : CommonField.flag b≤1 := by cases b <;> decide
  exact ⟨flag _,flag _⟩

def round (W R : ℕ) := R+45*W+200
def price (W R A C raw alg cand : ℕ) :=
  raw*round W R+alg*A+cand*C+40

def reserve (W R A C raw alg cand : ℕ)
    (v : Event N) : ℕ :=
  match v with
  | none => 0
  | some (z,_) => price W R A C raw (alg+1-(charge z).algebraic) (cand+1-(charge z).candidates)

theorem conserve (v : Event N) :
    R+expense A C v+reserve W R A C raw alg cand v+45*W+200 ≤
      price W R A C (raw+1) (alg+1) (cand+1) := by
  unfold price round
  rw [Nat.succ_mul raw,Nat.succ_mul alg,Nat.succ_mul cand]
  rcases v with _|⟨z,t⟩
  · simp only [expense,reserve]; omega
  obtain ⟨ha,hc⟩ := cost_le z
  have b (d n m : ℕ) (le : d≤1) : d*m + (n+1-d)*m = n*m+m := by
    rw [←Nat.add_mul,Nat.add_sub_of_le (by omega),Nat.succ_mul]
  simp only [expense,reserve,price,round]
  have ba := b _ alg A ha
  have bc := b _ cand C hc
  omega

end
end BitYSource.Frame
#print axioms BitYSource.Frame.again
#print axioms BitYSource.Frame.conserve
