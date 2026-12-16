module

public import BitTapeOrderLiftPrep

@[expose] public section

/-! Physical Hensel iteration with explicit setup, scratch reclamation,
unary count and retained coefficient streams. -/
namespace BitTape.Order.Lift
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Add (term Port bank)
open BitTape.Order.Stream (L record word)


set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def publicKeep (i : Slot) := decide (i.val < 6 ∨ i.val = 29)

def block (P : Block Port) : Block Slot :=
  (prepare.seq (iter P)).seq (Sweep.program publicKeep)

def price (C n d t : ℕ) := 4*n+2*d+64+(156*C+16000)*t

theorem exec {P : Block Port} {C : ℕ} (H : Center P C)
    (A : ℕ) (l w c : Word) (pos : 0<l.length) (hw : w.length=l.length) (hc : c.length=l.length)
    (t : ℕ) (s : Triple) (hq : 0<s.1) (hy : s.2.1.length=l.length) (hb : s.2.2.length=l.length) :
    (block P).Exec (publicIn l w c s (fuel t)) (publicIn l w c (iterateRun A l w c t s).1 [])
      (price C (word l).length l.length (iterateRun A l w c t s).2) := by
  have start := prepare_exec l w c s (fuel t) pos
  have loop := iter_exec H A l w c pos hw hc t s hq hy hb
  have blank : ∀ i, publicKeep i=false → (publicIn l w c s (fuel t) i).length ≤ 0 := by
    intro i e; fin_cases i <;> first | exact absurd e (by decide) | exact le_rfl
  have clear : Sweep.retain publicKeep (before l w c (iterateRun A l w c t s).1 []) =
      publicIn l w c (iterateRun A l w c t s).1 [] := by
    funext i; fin_cases i <;> rfl
  apply ((start.seq loop).sweep publicKeep blank clear).mono
  unfold price
  exact le_of_eq (by ring)

theorem paid {P : Block Port} {C : ℕ} (H : Center P C)
    (A : ℕ) (l w c : Word) (pos : 0<l.length) (hw : w.length=l.length) (hc : c.length=l.length)
    (t : ℕ) (s : Triple) (hq : 0<s.1) (hy : s.2.1.length=l.length) (hb : s.2.2.length=l.length) :
    (block P).Paid (publicIn l w c s (fuel t)) (publicIn l w c (iterateRun A l w c t s).1 [])
      (2*price C (word l).length l.length (iterateRun A l w c t s).2) :=
  (exec H A l w c pos hw hc t s hq hy hb).paid

end BitTape.Order.Lift
#print axioms BitTape.Order.Lift.paid
