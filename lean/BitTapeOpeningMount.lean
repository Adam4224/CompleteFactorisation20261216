module

public import BitTapeOpeningRate
public import BitTapePreHitMainSetup

@[expose] public section

noncomputable section
namespace BitTape.Opening
open BitXCode (T num)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open BitYPre (reportedTree)
open BitPublicAttempt (Ready)
open MainInternalChildLoop (Outcome)
open TreeIO (width tape)
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 23000
variable {k N : ℕ} {w t u : List Bool}

open BitTape.Compact (Stack)
open BitZPrice (index)
open BitYCutoff (f)
open PreHit
open SmallDivisor (out)
def wire : Link Port Stack where
  toSlot
    | .x => some .d
    | .arg => some .clock
    | .second => some .flag
    | _ => none
  fromSlot
    | .d => some .x
    | .clock => some .arg
    | .flag => some .second
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl


def initial (N j b k : ℕ) := Compact.setup (bin N) (bin j) (bin b) [] (tape (buffer k N [])) (bin 1)
def stage (N j b d : ℕ) (u : List Bool) :=
  Compact.setup (bin N) (bin j) (bin b) (bits u.reverse) (bin d) []
def block := wire.drawSub finish

variable [NeZero N] (r : Ready k N) {o : Outcome N (record k N)}

theorem consumed (h : Main.setup r w=some (o,t)) :
    ∃ u,w=u++t ∧ u.length≤limit k N ∧ Main.setup r u=some (o,[]) ∧
      ∀ j b, block.Exec (initial N j b k) (stage N j b (out (divisor o)) u) u (cost k N) := by
  have e : (reader r).read w=some (o,t) := (reads r w).trans h
  obtain ⟨u,s,p,_⟩ := Observe.trace e
  refine ⟨u,s,Observe.limit (parses r) p,(reads r u).symm.trans p,?_⟩
  intro j b
  apply wire.drawRun (exec r p)
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro i h;cases i <;> first | rfl | cases h

end BitTape.Opening
#print axioms BitTape.Opening.consumed
