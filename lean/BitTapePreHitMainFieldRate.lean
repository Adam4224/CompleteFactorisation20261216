module

public import BitTapePreHitMainFieldLoop
public import BitTapeOrderSelectedRate

@[expose] public section

/-! The maximum reached field cost is the cost of a single, possibly
input-dependent, slot. Its use in the proof requires no lookup or
maximization routine inside the machine. -/
noncomputable section
namespace BitTape.PreHit.Main.Itinerary
open BitTape.Order
open BitTape.Pick.Scalar (num)
open MainInternalChildLoop (Outcome)
open BitYBackend (Call Final Focus Rate)
open NativeMixedLedger (FieldSlot)
open LateAuxiliarySchedule (base)
open Filter
open LiteralArchiveSquare (itinerary multiplyFieldsRows)
open Loader (L Reg Wide Checked selected stream charge worst)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 60000
variable {k N : ℕ}

def price (N : ℕ) (z : Final k N) :=
  (N.size+1)*(charge z.call (Params.data N z).length+2)+1

theorem rate (late : 15≤k) : Rate (2*base k) (price (k:=k)) := by
  have b := Rate.bits (X:=Final k)
  have c := Rate.c (X:=Final k)
  have w := (Selected.rate late).pull (fun _ (z : Final k _) => worst z.call)
  have l := (c 2).left (Params.data_rate late)
  have m : Rate 0 (fun N (_ : Final k N) => Mod.Update.price N.size) := by
    simp only [Mod.Update.price_eq]
    exact (((c 6).left (b.pow 2)).add ((c 27).left b)).add (c 28)
  have t := ((w.add (l.widen w.sign)).add (((c 5).left b).widen w.sign)).add (m.widen w.sign)
  have u := (t.add ((c 27).widen w.sign)).add ((c 2).widen w.sign)
  exact ((b.add (c 1)).left u).add ((c 1).widen w.sign)

theorem physical_rate (late : 15≤k) : Rate (2*base k) (fun N (z : Final k N) => 2*price N z) :=
  (Rate.c 2).left (rate late)

theorem all_fields [NeZero N] (h : Checked k N) (z : Final k N) (a : ZMod N) :
    ∃ b : ZMod N, Loader.program.Exec (Loader.beginAt (Params.data N z) (selected z.call) a)
      (Loader.terminal (selected z.call) b
        (BitPublicBackendClock.itineraryRun 0 z.call.archive z.call.F z.call.ids (itinerary N.size) a).1)
      (price N z) := by
  rw [BitPublicBackendClock.itinerary_value 0 (NeZero.pos N)]
  have d := Loader.complete h z.call (itinerary N.size) a
    (D:=(Params.data N z).length) le_rfl
  have len : (itinerary N.size).length=N.size+1 := by simp [itinerary]
  rw [len] at d
  exact d

end BitTape.PreHit.Main.Itinerary
#print axioms BitTape.PreHit.Main.Itinerary.physical_rate
#print axioms BitTape.PreHit.Main.Itinerary.all_fields
