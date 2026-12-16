module

public import BitYReconstructItinerary
public import BitYFeasible

@[expose] public section

namespace BitYReconstruct
open BitYFeasible (Small)
set_option maxHeartbeats 1200000

theorem itineraryPrice_poly : ∃ d, ∀ B n U : ℕ, itineraryPrice B n U ≤ (B+n.size+U+2)^d := by
  let w := fun q : ℕ × ℕ × ℕ => q.1+q.2.1.size+q.2.2
  have i := Small.scale (w:=w)
  have c := Small.const (w:=w)
  have b : Small w (fun q=>q.1) := i.mono (fun q=>by unfold w; omega)
  have n : Small w (fun q=>q.2.1.size) := i.mono (fun q=>by unfold w; omega)
  have u : Small w (fun q=>q.2.2) := i.mono (fun q=>by unfold w; omega)
  have fee := (c 1000).mul ((b.add (c 1)).pow 2)
  have res := (c 700).mul ((n.add (c 1)).pow 2)
  have h : Small w (fun q=>itineraryPrice q.1 q.2.1 q.2.2) :=
    (((((u.add fee).add res).add ((c 250).mul b)).add ((c 100).mul n)).add (c 600)).add (c 10)
  obtain ⟨d,p⟩ := h
  exact ⟨d,fun a m t=>p (a,m,t)⟩

theorem itinerarySlotsWork_poly : ∃ d, ∀ k : ℕ, itinerarySlotsWork k ≤ (k+2)^d := by
  have i : Small id (fun n : ℕ=>n) := Small.scale
  have s : Small id Nat.size := i.mono (fun _=>Nat.size_le.mpr Nat.lt_two_pow_self)
  have r := (i.mul (((Small.const 30).mul s).add (.const 36))).add (.const 7)
  exact (r.add ((Small.const 20).mul i)).add (.const 20)

end BitYReconstruct
#print axioms BitYReconstruct.itineraryPrice_poly
#print axioms BitYReconstruct.itinerarySlotsWork_poly
