module

public import BitTapePrivateSourceData
public import BitTapeTrialHeader
public import BitTapeSuspend

@[expose] public section

/-! Serialize the entry key, bounded frame description and live
continuation. All recursive child calls reenter the same fixed loop. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num)
open BitYCost (Call)
open BitYSource.Rank (Request)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open TreeIO (state width)

variable {N : ℕ}

/-- The first field of `request` is the context passed to the children.
It may carry a new level and remaining depth. -/
def spec (request : T) (raw alg cand room : ℕ) :=
  T.pair request (.pair (num raw) (.pair (num alg) (.pair (num cand) (num room))))

def frame (ctx : T) (r : Request N) (raw alg cand : ℕ) := spec (Trial.request ctx r) raw alg cand r.params.room

def unavailable : T := .nil

def labelList (qs : List ℕ) := BitYPrivate.listTree num qs

def waiting (data : T) (parent : Atom) (qs : List ℕ) (fuel : ℕ) (done : Word) :=
  T.pair data (.pair (Log.atomTree parent) (.pair (labelList qs) (.pair (num fuel) (Log.wordTree done))))

def requestState (q K : T) := T.pair (.tag 0) (.pair q K)
def frameState (data K : T) := T.pair (.tag 1) (.pair data K)
def childrenState (jobs K : T) := T.pair (.tag 2) (.pair jobs K)
def returnState (o K : T) := T.pair (.tag 3) (.pair o K)

/-- The logical frame is classified once, before any new fair draw. -/
inductive Dispatched (N : ℕ) where
  | failed
  | empty
  | frame (ctx : T) (r : Request N) (raw alg cand : ℕ)

def dispatchTree : Dispatched N → T
  | .failed=>unavailable
  | .empty=>.pair .nil .nil
  | .frame ctx r raw alg cand=>frame ctx r raw alg cand

def invoke (D : Dispatched N) (once : Request N → SmallFactorStreamedTrials.Input
    (FifthRecursiveSourceTransaction.Result N Unit)) : SmallFactorStreamedTrials.Input (Outcome N Word) :=
  match D with
  | .failed=>SmallFactorStreamedTrials.ret .failed
  | .empty=>SmallFactorStreamedTrials.ret (.row [])
  | .frame _ r a b c=>BitYSource.Frame.run (once r) a b c

def Boundary (dispatch : T) (key : T) (d : Dispatched N) (W : ℕ) :=
  width key≤W ∧ width (dispatchTree d)≤W ∧ Call dispatch key (dispatchTree d) W

end BitTape.Private.Source
