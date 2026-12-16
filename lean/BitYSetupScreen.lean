module

public import BitYSetupDerivative
public import BitYSetupFieldAdapter

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open BitXCode (index)
namespace Field
open BitYFeasible BitYPre
open BitYMetadata (Signed)
open MainParentChildIncidences (tapeForm)
namespace Guard

open BitNumericalRationalSetup (guard finishGuard)
def failed : T := .pair (.tag 0) .nil
def factor (c : ℕ) : T := .pair (.tag 2) (.pair (num c) (.pair .nil .nil))
def pass (f : T) : T := .pair (.tag 1) (.pair f .nil)

def out {N n : ℕ} : Outcome N (Form (n+2)) → T
  | .failed => failed
  | .factor d _ => factor d
  | .row f => pass (fn f)

theorem out_ok {N n : ℕ} (a : Outcome N (Form (n+2))) : OutcomeR N (FieldR n) a (out a) := by
  cases a with
  | failed => exact ⟨rfl,trivial⟩
  | factor d _ => exact ⟨rfl,rfl,rfl,trivial⟩
  | row f => exact ⟨rfl,value f,trivial⟩

def screen (N z : ℕ) (next : T) :=
  if z.gcd N=1 then next else if z=0 then failed else factor (z.gcd N)

def guarded {N n : ℕ} [NeZero N] (z : ZMod N) (success : Outcome N (Form (n+2))) :=
  match guard z with
  | .error e => finishGuard e
  | .ok () => success

theorem guarded_out {N n : ℕ} [NeZero N] (z : ZMod N) (success : Outcome N (Form (n+2))) :
    out (guarded z success)=screen N z.val (out success) := by
  unfold guarded BitNumericalRationalSetup.guard screen
  by_cases unit : z.val.gcd N=1
  · simp only [unit,↓reduceDIte,↓reduceIte]
  rw [dite_eq_right unit,ite_eq_right unit]
  by_cases hz : z=0
  · rw [dite_eq_left hz,ite_eq_left (by simp [hz])]
    rfl
  rw [dite_eq_right hz,ite_eq_right (by simpa using hz)]
  rfl

def reject (N c : ℕ) :=
  if N%c=0 then (if 2≤c then (if c+1≤N then factor c else failed) else failed) else failed

def lastStage (s : Input) :=
  screen s.N (F s (Fin.last (s.n+2)):ZMod s.N).val
    (screen s.N (deriv s).val (pass (fn (F s))))
def decision (s : Input) :=
  let c := PhysicalFieldSetup.content (F s)
  screen s.N (s.Q:ZMod s.N).val
    (if none∈s.xs then failed else if c=1 then lastStage s else reject s.N c)

theorem decision_eq {N n Q r : ℕ} [NeZero N] (f : Form (n+2)) (xs : List (Option ℤ))
    (v : T) (K B : ℕ)
    (cost : ∀ j, Call v (num j.val) (integer (f j)) K)
    (base : ∀ j, (f j).natAbs.size ≤ B)
    (tape : ∀ i, (read xs i).natAbs.size ≤ B) :
    out (BitNumericalFieldSetup.run (N:=N) Q r f xs)=
      decision ⟨N,n,Q,r,f,v,xs,K,B,NeZero.pos N,cost,base,tape⟩ := by
  let s : Input := ⟨N,n,Q,r,f,v,xs,K,B,NeZero.pos N,cost,base,tape⟩
  let c := PhysicalFieldSetup.content (F s)
  let success := guarded (F s (Fin.last (n+2)):ZMod N)
    (guarded (deriv s : ZMod N) (.row (F s)))
  let res : Outcome N (Form (n+2)) := if none∈xs then .failed else
    if c=1 then success else
    if ok : c∣N ∧ 1<c ∧ c<N then .factor c ⟨ok.2.1,ok.2.2,ok.1⟩ else .failed
  change out (guarded (Q:ZMod N) res) =
    screen N (Q:ZMod N).val (if none∈xs then failed else if c=1 then lastStage s else reject N c)
  rw [guarded_out]
  apply congrArg (screen N (Q:ZMod N).val)
  unfold res
  split
  · rfl
  split
  · unfold success
    rw [guarded_out,guarded_out]
    rfl
  split
  · next h =>
      rw [reject,ite_eq_left (Nat.mod_eq_zero_of_dvd h.1),ite_eq_left (show 2≤c from h.2.1),ite_eq_left (show c+1≤N from h.2.2)]
      rfl
  · next h =>
      unfold reject
      split
      · next h1 =>
          split
          · next h2 =>
              rw [ite_eq_right (fun h3 : c+1≤N => h ⟨Nat.dvd_of_mod_eq_zero h1,h2,h3⟩)]
              rfl
          · rfl
      · rfl

end Guard
end Field
end
end BitYSetup
#print axioms BitYSetup.Field.Guard.decision_eq
