module

public import BitTapePackData
public import BitTapeDrawSubcall

@[expose] public section

/-! A field sweep returns its result with the consumed demand already
attached to any successful pivot. The controller strips this tag and
appends exactly the corresponding serialized pivot to the archive. -/
namespace BitTape.Packing.Queue
open BitXCode (T num)
open TreeIO (tape width state)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open ReachedAuxiliaryPivot (Returned)
open Compact (bin)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 56000
variable {N s : ℕ}

abbrev Answer (N s : ℕ) := Outcome N (Fin s × Word)
def replyTree (p : ℕ) : Answer N s → T
  | .failed => .pair (.tag 0) .nil
  | .factor d _ => .pair (.tag 2) (num d)
  | .row r => .pair (.tag 1) (pivotTree ((p,1),r))

inductive Port where | labels | ctx | pivots | result | ok
  deriving DecidableEq
instance : Fintype Port := ⟨{.labels,.ctx,.pivots,.result,.ok},by intro i;cases i <;> simp⟩

def bank {A : Type} (l c p r o : A) : Port → A
  | .labels => l
  | .ctx => c
  | .pivots => p
  | .result => r
  | .ok => o

def initial (ctx : T) (ps : List ℕ) : Store Port Cell :=
  bank (batch num ps) (tape ctx) [] [] []

def output (ctx : T) : Returned N s → Store Port Cell
  | .failed => bank [] (tape ctx) [] [] [.bit false]
  | .factor d _ => bank [] (tape ctx) [] (bin d) []
  | .row rs => bank [] (tape ctx) (pivots rs) [] [.bit true]

def Paid (P : Draw.Block Pair.Port) (ctx : T) (M K p : ℕ) (o : Answer N s)
    (u : List Bool) : Prop :=
  width (num p) ≤ M ∧ width (replyTree p o) ≤ M ∧
  P.Exec (state (.pair ctx (num p)) true) (state (replyTree p o) false) u K

end BitTape.Packing.Queue
#print axioms BitTape.Packing.Queue.replyTree
