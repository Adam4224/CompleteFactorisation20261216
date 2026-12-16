module

public import BitYNumberBuild

@[expose] public section

noncomputable section
namespace BitYNumber
open BitXCode BitYFeasible BitYSeed
open BitPrivateNumberSchedule (baseBits baseRat high proposed step level width rational inverse)
open BitSeedSelection.IntegerSchedule (mainTime mainTop mainDegree mainHeight ceilSqrt)
open BitPrivateNumberSchedule (reserve interior)
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
variable {S : Type} {e : S → T} {w n k d j : S → ℕ}
open FifthPrintedRawQuota (repeats theta delta internalLoss sourceLoss)
open LateInternalCounterQuotas (rawHi rawLo algHi algLo)
open FifthPrintedStoppedSource (rawFromInverse)
open BitPrivateNumberSchedule (frame schedule)

structure Query (α : Type) where
  k : ℕ
  N : ℕ
  i : α

def unit (k N : ℕ) := k + 2^k + N.size
def baseEnv (k N : ℕ) := T.pair (num k) (num N)

variable {α : Type}
def Query.env (idx : α → ℕ) (s : Query α) := T.pair (baseEnv s.k s.N) (num (idx s.i))
def Query.size (idx : α → ℕ) (s : Query α) := unit s.k s.N + idx s.i

theorem argK (idx : α → ℕ) : Bounded (Query.env idx) (Query.size idx) Query.k := by
  have h : Small (Query.size idx) Query.k := Small.scale.mono
    (fun s => by unfold Query.size unit; generalize 2^s.k = m; omega)
  exact ⟨Num.of_small h Fast.input.left.left,h⟩
theorem argD (idx : α → ℕ) : Den (Query.size idx) Query.k :=
  Small.scale.mono (fun s => by unfold Query.size unit; generalize 2^s.k = m; omega)
theorem argN (idx : α → ℕ) : Num (Query.env idx) (Query.size idx) Query.N :=
  ⟨Small.scale.mono (fun s => by unfold Query.size unit; generalize 2^s.k = m; omega),Fast.input.left.right⟩
theorem argI (idx : α → ℕ) : Bounded (Query.env idx) (Query.size idx) (fun s => idx s.i) := by
  have h : Small (Query.size idx) (fun s => idx s.i) := Small.scale.mono (fun s => Nat.le_add_left _ _)
  exact ⟨Num.of_small h Fast.input.right,h⟩

abbrev topIn := Query.env (fun i : Fin 5 => i.val)
abbrev topSize := Query.size (fun i : Fin 5 => i.val)
abbrev atIn := Query.env (fun i : ℕ => i)
abbrev atSize := Query.size (fun i : ℕ => i)
def trow (s : Query (Fin 5)) := BitPrivateNumberSchedule.top s.k s.N s.i
def entry (s : Query ℕ) := (schedule s.k s.N).atLevel s.i

theorem topData : TopData topIn topSize trow :=
  topCost (i:=Query.i) (argK _) (argD _) (argN _) (argI _).num
theorem bitsData : Bounded atIn atSize (fun s => (entry s).bits) :=
  levels (argK _) (argD _) (argN _) (argI _)
theorem frameData : FrameData atIn atSize (fun s => (entry s).frame) :=
  frameCost (argK _) (argD _) (argN _) bitsData

def atTree (s : Query ℕ) := T.pair (num (entry s).bits) (.pair (FrameTree (entry s).frame) .nil)
def startTree (s : Query ℕ) := T.pair (num (schedule s.k s.N).terminal) (num (schedule s.k s.N).maxLabel)

theorem entry_fast : Fast atIn atSize atTree :=
  bitsData.num.fast.pair (frameData.fast.pair (Fast.const .nil))

theorem start_fast : Fast atIn atSize startTree :=
  (baseCost (argK _) (argN _)).num.fast.pair
    (levels (argK _) (argD _) (argN _) (.const 1)).num.fast

theorem at_repr (s : Query ℕ) : BitYSource.RLevel (entry s) (atTree s) :=
  ⟨rfl,Frame_repr _,trivial⟩

end BitYNumber
#print axioms BitYNumber.entry_fast
#print axioms BitYNumber.start_fast
