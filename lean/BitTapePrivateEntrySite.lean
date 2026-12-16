module

public import BitTapePrivateEntryData
public import BitTapePrivateSourceHeader
public import BitTapeAuxPatchIO

@[expose] public section

/-! Private itinerary at a reached prime. Skipping a cut consumes a level
without consuming a draw or installing a return frame. -/
noncomputable section
namespace BitTape.Private.Entry
open BitXCode (T num integer residue)
open TreeIO (state width)
open BitYCost (Call Within)
open BitYBackend (Rate)
open BitYSource.Forms (region)
open BitYSource.Climb (recursor)
open BitPrivateNumberSchedule (top schedule)
open BitYNumber (topTree schedTree)
open Source (outTree Dispatched dispatchTree childRequest invoke)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitPrivateTopInput (slope)
open BitPrivateSinglePrime (slot)
open MainRoutedSchedule (route)
open BitYSource
open BitYSource.Rank (Request)
open BitCantorBudgetedTrial (execute)
open BitPrivateRecursiveInput (launch legalTest)
open Filter
set_option maxRecDepth 35000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 90000
variable {k N M h j p q : ℕ} {D : T}
namespace Setting
variable (a : Setting k N)

def ctx (l : Bool) (h j : ℕ) := T.pair (.pair (.bit l) .nil)
  (.pair a.key (.pair (num h) (num j)))
def upper (i : Fin 5) := launch a.rh a.grh execute N a.s.Q a.s.r (schedule k N)
  (Forms.form true a.s) a.bad N.size.size (route i)
def lower (h j : ℕ) := Climb.next a.rh a.grh (region N a.bad true a.s) (schedule k N) h j
def first (p : ℕ) (i : Fin 5) := (region N a.bad false a.s).top p
  (slope p a.s.Q a.s.r).val (a.upper i) .nil (top k N i)
def later (p : ℕ) (s : ZMod p) (h j : ℕ) := (region N a.bad true a.s).internal p
  s.val (a.lower h j) .nil ((schedule k N).atLevel j).frame

def start (p : ℕ) (i : Fin 5) : Dispatched N :=
  let b := top k N i
  .frame (a.ctx false N.size.size (route i)) (a.first p i) b.raw b.algebraic b.candidates
def stage (p : ℕ) (s : ZMod p) (h j : ℕ) : Dispatched N :=
  let b := ((schedule k N).atLevel j).frame
  .frame (a.ctx true h j) (a.later p s h j) b.raw b.algebraic b.candidates
def skip (a : Setting k N) (p : ℕ) (s : ZMod p) : ℕ→ℕ→Dispatched N
  | 0,_ => .failed
  | h+1,j =>
    let e := (schedule k N).atLevel (j+1)
    if p≤2^e.bits then
      if p≤2^e.frame.cut then skip a p s h (j+1) else a.stage p s h (j+1)
    else .failed
def choose (l : Bool) (p : ℕ) (s : ZMod p) (h j : ℕ) : Dispatched N :=
  if p≤2^(schedule k N).terminal then (if l then .failed else .empty)
  else if p≤2^(schedule k N).maxLabel then a.skip p s h j else .failed
def once (l : Bool) (r : Request N) := r.trial a.rh a.grh l

theorem root (p : ℕ) : a.source p = invoke (a.start p (slot N p)) (a.once false) := by
  change _ = BitYSource.Frame.run (((region N a.bad false a.s).top p
    (slope p a.s.Q a.s.r).val (a.upper (slot N p)) .nil (top k N (slot N p))).trial a.rh a.grh false) _ _ _
  rw [Rank.Region.top_trial]
  rfl

theorem steps (p : ℕ) (s : ZMod p) (h j : ℕ) :
    recursor a.rh a.grh (region N a.bad true a.s) (schedule k N) h j p s =
      invoke (a.skip p s h j) (a.once true) := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih =>
    rw [Climb.rec_step,skip]
    split
    · split
      · exact ih _
      · change _ = BitYSource.Frame.run (((region N a.bad true a.s).internal p
          s.val (a.lower h (j+1)) .nil ((schedule k N).atLevel (j+1)).frame).trial a.rh a.grh true) _ _ _
        rw [Rank.Region.int_trial]
        rfl
    · rfl

def branch (l : Bool) (h j : ℕ) := if l then a.lower h j else
  launch a.rh a.grh execute N a.s.Q a.s.r (schedule k N)
    (Forms.form true a.s) a.bad h j

theorem child (l : Bool) (h j p : ℕ) (s : ZMod p) (hp : p.Prime) :
    a.branch l h j p s = invoke (a.choose l p s h j) (a.once true) := by
  have prime := (NativeLiteralPrimeTest.correct a.rh a.grh p).mpr hp
  have e := a.steps p s h j
  funext w
  by_cases lo : p≤2^(schedule k N).terminal
  · cases l <;> simp only [branch,lower,Climb.next,BitPrivateRecursiveInput.launch,choose,legalTest,prime,
      lo, Nat.not_lt.mpr lo,false_and,decide_false,Bool.and_false,Bool.false_eq_true,
      ite_true,ite_false] <;> rfl
  have lt := Nat.lt_of_not_ge lo
  by_cases hi : p≤2^(schedule k N).maxLabel
  · cases l <;> simp only [branch,lower,Climb.next,BitPrivateRecursiveInput.launch,choose,legalTest,prime,
      lo,lt,hi,true_and,decide_true,Bool.and_true,Bool.false_eq_true,ite_true,ite_false] <;>
      exact congrFun e w
  · cases l <;> simp only [branch,lower,Climb.next,BitPrivateRecursiveInput.launch,choose,legalTest,prime,
      lo,lt,hi,true_and,decide_false,Bool.and_false,Bool.false_eq_true,ite_true,ite_false] <;> rfl

end Setting
end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.Setting.child
#print axioms BitTape.Private.Entry.Setting.root
