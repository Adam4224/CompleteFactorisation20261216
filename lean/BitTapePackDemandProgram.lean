module

public import BitTapePackDemandOrder
public import BitTapePackDemandVisit
public import BitTapePackDemandStrip
public import BitTapePackBefore
public import BitTapePackContracts

@[expose] public section

/-! Demand extraction and labeling use a constant pool of scratch registers.
The scale depends on one private record and the binary length of the count. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Word)
open Survey (wr state largest)
open BitPublicDemandClock (select)
noncomputable section
namespace Demand
variable {n M k N : ℕ}


open Once (bank Port)
open Order.Lift (Slot Mem cp)


def cap (M n : ℕ) := 5*M+clock M+n.size+10
def room (M n : ℕ) := 20*cap M n + 10

def wiring : Link Slot Port where
  toSlot i := match i.val with
    | 0 => some .x
    | 1 => some .out
    | _ => none
  fromSlot
    | .x => some 0
    | .out => some 1
  forward := by intro i j e;fin_cases i <;> cases e <;> rfl
  backward := by intro i j e;cases i <;> cases e <;> rfl

def mem (x y : L) : Mem := fun i=>match i.val with
  | 0 => x
  | 1 => y
  | _ => []

theorem wire {P : Block Slot} {x y z : L} (h : P.Exec (mem x y) (mem z y) n) :
    (wiring.subcall P).Exec (bank x y) (bank z y) n :=
  wiring.subrun h (by intro i;fin_cases i <;> rfl) (by intro i;fin_cases i <;> rfl)
    (by intro i e;cases i <;> cases e)

def program : Block Slot :=
  ((((((((((((Order.Lift.lit 3 [.bit true]).seq (cp 1 2)).seq (Wire.call Push.block 3 0)).seq (Wire.call Push.block 3 4)).seq (Wire.call Push.block 3 4)).seq (Wire.call (Wire.walk (Survey.solver code).code) 3 2)).seq (Wire.call (Survey.Before.block false) 3 5)).seq (Wire.call (Survey.Before.block true) 3 0)).seq (Block.clear 3)).seq (Wire.call (Wire.walk Emit.fast.code) 5 2)).seq (Block.clear 5)).seq (Wire.call Dictionary.program 0 2)).seq (Wire.call Strip.block 0 2)

def block := wiring.subcall program

def price (M n : ℕ) :=
  (3) + 1 +
  (3*(n*(M+1))+4) + 1 +
  (5*M+2) + 1 +
  (Push.price 0) + 1 +
  (Push.price 0) + 1 +
  (Walk.price (Survey.solver code).code ((Survey.solver code).fee (Survey.cap (cap M n))) n) + 1 +
  (Survey.Before.cost false (room M n)) + 1 +
  (Survey.Before.cost true (room M n)) + 1 +
  (room M n+2) + 1 +
  (Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap (room M n))) n) + 1 +
  (4*room M n+1+2) + 1 +
  (Dictionary.cost (room M n) (n*M)) + 1 +
  (Strip.price (room M n) (n*M))

theorem price_rate {X : ℕ→Type} {a : ℝ} {m n : Cost X} (h : Rate 0 m) (g : Rate a n) :
    Rate a (fun N x=>price (m N x) (n N x)) := by
  have ct (i : ℕ) := (Rate.c (X:=X) i).widen g.sign
  have c : Rate 0 (fun N x=>clock (m N x)) :=
    ((((Rate.c 60).left h).add (.c 8)).add
      ((h.right (((Rate.c 38).left h).add (.c 90))).add (.c 6))).add (.c 24)
  have i := ((((Rate.c 5).left h).add c).add g.size).add (.c 10)
  have w := ((Rate.c 20).left i).add (.c 10)
  have p := (Survey.solver code).fee_rate (((Rate.c 30).left i).add (.c 30))
  have t := Emit.fast.fee_rate ((Rate.c 20).left ((w.add (.c 1)).pow 2))
  exact Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (ct _)
    (Wire.cp_rate (g.right (h.add (.c 1)))))
    ((((Rate.c 5).left h).add (.c 2)).widen g.sign))
    (ct _))
    (ct _))
    (Walk.price_rate _ p g))
    ((Survey.Before.rate false w).widen g.sign))
    ((Survey.Before.rate true w).widen g.sign))
    ((Wire.clear_rate w).widen g.sign))
    (Walk.price_rate _ t g))
    ((Wire.clear_rate (((Rate.c 4).left w).add (.c 1))).widen g.sign))
    (Dictionary.rate w (g.right h)))
    (((g.right h).right (((Rate.c 6).left w).add (.c 5))).add (ct _))

theorem costs : Costs price := by intro X a m n;exact price_rate

end Demand
end
end BitTape.Packing
#print axioms BitTape.Packing.Demand.price_rate
