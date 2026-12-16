module

public import BitTapePrivateLog
public import BitYSourceQuota

@[expose] public section

/-! Compact public/private trial replies. The unread fair suffix remains
at the actual fair head and does not enter these tree records. -/
namespace BitTape.Private.Source
open BitXCode (T num residue)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open FifthRecursiveSourceTransaction (Result)
open BitPrivateFrameInput (charge)

variable {N : ℕ}

def outTree : Outcome N Word → T
  | .failed => .pair (.tag 0) .nil
  | .row w => .pair (.tag 1) (Log.wordTree w)
  | .factor d _ => .pair (.tag 2) (num d)

def eventTree (z : Result N Unit) :=
  T.pair (num (charge z).algebraic) (.pair (num (charge z).candidates) (outTree z.outcome))

def childRequest (ctx : T) (q : ℕ) (s : ZMod q) :=
  T.pair ctx (.pair (num q) (residue q s))

end BitTape.Private.Source
