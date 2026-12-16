module

public import BitTapePackConnect
public import BitTapePackMeasure
public import BitTapePackIndex
public import BitTapePackCollect
public import BitTapePackDistribute
public import BitTapePackDeliver

@[expose] public section

/-! Complete deterministic preparation from retained records, public
pivot replies, the scalar log and the fixed set of header tapes. -/
namespace BitTape.Packing
open BitXCode (T num)
open TreeIO (tape width)
open BitYBackend (Final Rate Cost)
open Order.Lift (Slot Mem put cp cp_run mv mv_run erase)
open Once (Port bank)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 56000
noncomputable section

open LateAuxiliarySchedule (base)
open BitPrivateInitializedSlot (raw)
open BitSparseCost (front)
open Pick.Live (actual)
open BitTape.Compact (bin)
open Survey (main aux m₀ largest state target priv piv)
open Header (args info allowance)
variable {k N M : ℕ} {z : Final k N} {ctx : T}

open Filter Build

def block : Block Wide :=
  link.subcall ((((Measure.block.seq Index.block).seq Collect.block).seq Distribute.block).seq
    Deliver.block)
def price (M N : ℕ) (z : Final k N) :=
  Measure.cost M z + 1 + Index.cost M z + 1 + Collect.cost M z + 1 + Distribute.cost M z +
    1 + Deliver.cost M z

theorem run (late : 15≤k) : ∀ᶠ N : ℕ in atTop, ∀ (z : Final k N) (ctx : T) (M : ℕ),
    Valid z ctx M → block.Exec (Packing.initial z ctx) (Packing.output z) (price M N z) := by
  filter_upwards [Archive.eventual late] with N a z ctx M h
  exact connect (((((Measure.exec h).seq (Index.exec h)).seq (Collect.exec h)).seq
    (Distribute.exec h)).seq (Deliver.exec h (a z)))

theorem price_rate (late : 15≤k) {m : Cost (Final k)} (h : Rate 0 m) :
    Rate (2*base k) (fun N z=>price (m N z) N z) := by
  have a := (Metrics.count late).sign
  exact Wire.seq (Wire.seq (Wire.seq (Wire.seq (Measure.rate late h).double (Index.rate late h).double)
    ((Collect.rate late h).widen a)) ((Distribute.rate late h).widen a))
    (Deliver.rate late h)

theorem spec : Spec block (@price) := fun h=>run h
theorem costs : Costs (@price) := by intro k h m r;exact price_rate h r

end
end BitTape.Packing
#print axioms BitTape.Packing.spec
#print axioms BitTape.Packing.costs
