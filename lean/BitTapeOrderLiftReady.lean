module

public import BitTapeOrderLift
public import BitTapeOrderEuclid
public import BitTapeOrderDivisible
public import BitTapeOrderCenter

@[expose] public section

/-! Install the concrete signed arithmetic leaves in the Hensel blocks. -/
namespace BitTape.Order.Lift

theorem center : Center BitTape.Order.Center.block 12 :=
  fun A _ _ h => BitTape.Order.Center.paid A h

theorem quotient : Quotient BitTape.Order.Div.block 4 :=
  fun A _ _ h => BitTape.Order.Div.paid A h

theorem divides : Divides BitTape.Order.Divisible.block 4 :=
  fun A _ _ h => BitTape.Order.Divisible.paid A h

open LiteralPublicOrder BitPublicLiftClock

theorem ready (A : ℕ) (l w c : Word) (pos : 0<l.length) (hw : w.length=l.length) (hc : c.length=l.length)
    (t : ℕ) (s : Triple) (hq : 0<s.1) (hy : s.2.1.length=l.length) (hb : s.2.2.length=l.length) :
    (block BitTape.Order.Center.block).Paid (publicIn l w c s (fuel t)) (publicIn l w c (iterateRun A l w c t s).1 [])
      (2*price 12 (Stream.word l).length l.length (iterateRun A l w c t s).2) :=
  paid center A l w c pos hw hc t s hq hy hb

end BitTape.Order.Lift
#print axioms BitTape.Order.Lift.ready
