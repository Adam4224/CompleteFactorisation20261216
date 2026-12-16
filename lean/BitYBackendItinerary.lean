module

public import BitYBackendField

@[expose] public section

/-! Sum over the fixed itinerary of one main and b auxiliary fields,
regardless of early termination. -/
namespace BitYBackend
open Filter Real IntegerInputScales
open LateAuxiliarySchedule (base)
open NativeMixedLedger (FieldSlot)
open BitPublicReconstructionReserve (itineraryBudget fieldBudget)
open BitPublicModularClock (unitTicks)
open LiteralArchiveSquare (itinerary)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace Call
variable {k : ℕ}

theorem sum {a : ℝ} {f : Cost (Focus k)} (r : Rate a f) :
    Rate a (fun N (x : Call k N)=>((itinerary N.size).map (fun j=>f N ⟨x,j⟩)).sum) := by
  refine ⟨r.sign,fun η pos=>?_⟩
  have s := BitYSparse.Small.size.add (BitYSparse.Small.const 1)
  filter_upwards [r.bound _ (half_pos pos),s _ (half_pos pos)] with N h count
  intro x
  let R := exp ((a+η/2)*H N)
  have bound (j : FieldSlot N.size) (_ : j∈itinerary N.size) : f N ⟨x,j⟩ ≤ ⌊R⌋₊ :=
    Nat.le_floor (h _)
  have total : ((itinerary N.size).map (fun j=>f N ⟨x,j⟩)).sum ≤ (N.size+1)*⌊R⌋₊ := by
    have ht := BitFlagLists.sum_bound (itinerary N.size) bound
    simpa only [BitFlagLists.sumPrice,itinerary,List.length_cons,List.length_map,List.length_finRange] using ht
  apply (Nat.cast_le.mpr total).trans
  rw [Nat.cast_mul]
  refine (mul_le_mul count (Nat.floor_le (exp_pos _).le) (Nat.cast_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

theorem itinerary_rate (late : 15≤k) :
    Rate (2*base k) (fun N (x : Call k N)=>itineraryBudget 0 x.archive x.F x.ids (itinerary N.size)) := by
  have p := Focus.price late
  have t := Rate.c (X:=Focus k) (0+1)
  have u := (Focus.room late).unit
  have inside := (p.add (u.widen p.sign)).add (t.widen p.sign)
  exact ((Rate.c (0+1)).widen p.sign).add (sum inside)

end Call
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Call.itinerary_rate
