module

public import BitTapePrivateSourceEngine
public import BitTapeScreenReport
public import BitTapePrivateEntryDone
public import BitTapePublicDone

@[expose] public section

/-! Instantiate the same recursive source interpreter for both families
of requests. The tape controllers are independent of the schedule, the
input modulus and the cost envelopes. -/
noncomputable section
namespace BitTape.Sharp
open BitTape.Private.Entry (reader)
open BitTape.Private.Entry.Setting (dispatch controller)
set_option maxRecDepth 52000
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 220000

def primes := Private.Source.program (dispatch reader) (controller reader ScreenReport.block)
def auxiliary := Private.Source.program Public.Field.dispatch (Trial.Auxiliary.runner Public.coefficient ScreenReport.block)
def queue := Packing.Queue.block (Public.Sweep.block auxiliary)

theorem private_paid {k : ℕ} (late : 15≤k) : ∃ W, Private.Entry.Spec primes k W := by
  obtain ⟨_,engine⟩ := Private.Source.realize (dispatch reader) (controller reader ScreenReport.block)
  exact Private.Entry.paid late ScreenReport.all_exec engine

theorem public_paid {k : ℕ} (late : 15≤k) : Public.Paid queue k := by
  obtain ⟨_,engine⟩ := Private.Source.realize Public.Field.dispatch (Trial.Auxiliary.runner Public.coefficient ScreenReport.block)
  exact Public.paid late ScreenReport.all_exec engine

end BitTape.Sharp
#print axioms BitTape.Sharp.private_paid
#print axioms BitTape.Sharp.public_paid
