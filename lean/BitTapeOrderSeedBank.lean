module

public import BitTapeOrderLift

@[expose] public section

/-! Physical boundary for one checked root candidate. A successful
answer has positive length and is distinguished from a blank tape. -/
namespace BitTape.Order.Seed
open LiteralPublicOrder BitPublicLiftClock
open BitTape.Order.Stream (L word)

inductive Port where
  | low | target | fuel | w | y | b | out
  deriving DecidableEq

instance : Fintype Port where
  elems := {.low,.target,.fuel,.w,.y,.b,.out}
  complete i := by cases i <;> simp

def result : Option Word → L
  | none => []
  | some a => word a

def setup (l target : Word) (t : ℕ) (w y b : Word) (r : Option Word) : Store Port Cell
  | .low => word l
  | .target => word target
  | .fuel => Lift.fuel t
  | .w => word w
  | .y => word y
  | .b => word b
  | .out => result r

theorem success {A : ℕ} {l target : Word} {t : ℕ} {w y b a : Word}
    (pos : 0<l.length) (ht : target.length=l.length)
    (hw : w.length=l.length) (hy : y.length=l.length) (hb : b.length=l.length)
    (h : (seedRun A l target t w y b).1=some a) : a.length=l.length := by
  rw [seed_value,LiteralPublicRootLift.seeds] at h
  split at h
  · dsimp only at h
    split at h <;> cases h
    exact (LiteralPublicRootLift.word_branch l target w y b pos ht hw hy hb t).1
  · cases h

theorem present {A : ℕ} {l target : Word} {t : ℕ} {w y b a : Word}
    (pos : 0<l.length) (ht : target.length=l.length)
    (hw : w.length=l.length) (hy : y.length=l.length) (hb : b.length=l.length)
    (h : (seedRun A l target t w y b).1=some a) : word a ≠ [] := by
  have size := success pos ht hw hy hb h
  cases a with
  | nil => simp at size; omega
  | cons => exact Stream.word_ne _ _

end BitTape.Order.Seed
#print axioms BitTape.Order.Seed.present
