module

public import BitYReconstructItineraryLoop
public import BitYPreRange

@[expose] public section

/-! Prepare the base slot and finite auxiliary slots in source order,
and run the public itinerary with the specified initial residue. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open NativeMixedLedger (Family Archive FieldSlot)
open BitYFamily (slot)
open MainInternalChildLoop (Outcome)
open BitPublicBackendClock (fieldRun itineraryRun)
open BitPublicModularClock (unitTicks)
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000
variable {n k raw A B U : ℕ} {F : Family n k} {archive : Archive raw k}
variable {ids : List archive.Row} {js : List (FieldSlot k)} {z : ZMod n} {f : T}

open LiteralArchiveSquare (itinerary)
variable {M N K G S X ρ : T} {i j l p q : ℕ}

def slotLoop := T.arg.branch T.nil.literal
  ((T.arg.fst.mk T.nil.literal).mk (T.self.app T.arg.snd))
def itinerarySlots (K : T) := T.nil.literal.mk (slotLoop.lam.app (rangeCode.app K))

theorem slot_loop (xs : List (Fin k)) (ρ : T) :
    Within slotLoop (push (nums (xs.map Fin.val)) slotLoop ρ)
      (listTree slot (xs.map some)) (20*xs.length+6) := by
  induction xs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons r xs ih =>
    have arg := Within.arg (x:=T.pair (num r.val) (nums (xs.map Fin.val))) (f:=.pair slotLoop ρ)
    exact (Within.yes arg (Within.mk (Within.mk arg.left Within.literal)
      (Within.app Within.self arg.right ih))).mono (by rw [List.length_cons]; omega)

def itinerarySlotsWork (k : ℕ) := rangeCost k+20*k+20

theorem slots_counted (hk : Within K ρ (num k) i) :
    Within (itinerarySlots K) ρ (listTree slot (itinerary k)) (i+itinerarySlotsWork k) := by
  have r := range_counted hk
  rw [←finRange_values] at r
  have q := slot_loop (List.finRange k) ρ
  rw [List.length_finRange] at q
  exact (Within.mk .literal (Within.app .lam r q)).mono (by unfold itinerarySlotsWork; omega)

def itineraryCode (M N G S X : T) :=
  (Itinerary.walk.literal.mk (M.mk (N.mk G))).app (S.mk X)

def itineraryPrice (B n U : ℕ) := itineraryWork B n U+10

theorem itinerary_counted (pos : 0<n)
    (fields : Itinerary.Fields A archive F ids js f U B)
    (hm : Within M ρ (num A) i) (hn : Within N ρ (num n) j)
    (hf : Within G ρ f l) (hs : Within S ρ (listTree slot js) p) (hx : Within X ρ (residue n z) q)
    (fit : (itineraryRun A archive F ids js z).2.size ≤ B) :
    Within (itineraryCode M N G S X) ρ
      (runTree (outcomeTree (residue n)) (itineraryRun A archive F ids js z))
      (i+j+l+p+q+itineraryPrice B n U*((itineraryRun A archive F ids js z).2+1)) := by
  have body := Itinerary.loop pos fields fit
  have fn := Within.mk (Within.literal (y:=Itinerary.walk)) (Within.mk hm (Within.mk hn hf))
  exact (Within.app fn (Within.mk hs hx) body).mono (by unfold itineraryPrice; rw [Nat.add_mul]; omega)

end BitYReconstruct
#print axioms BitYReconstruct.slots_counted
#print axioms BitYReconstruct.itinerary_counted
