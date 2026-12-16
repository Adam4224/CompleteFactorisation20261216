module

public import BitGenusCMFVDomain

@[expose] public section

/-! Valuation of the tuple of theta values at all sixteen half-period
translates. This size is one precisely on the Kummer domain. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)

def mag (x : V) := O.valuation (N.f.unitary x)

def size (x : V) := Finset.univ.sup' Finset.univ_nonempty
  (fun t => N.mag (x+half (L.ι (L.rep t))))

theorem attain (x : V) : ∃ m, N.size x = N.mag (x + half (L.ι m)) := by
  obtain ⟨t,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun t => N.mag (x+half (L.ι (L.rep t))))
  exact ⟨L.rep t,h⟩

theorem mag_eq {x y : V} (hx : x ∈ L.rational) (h : L.proj x = L.proj y) :
    N.mag x = N.mag y := val_congr N.f O hx h

theorem mag_neg (x : V) : N.mag (-x) = N.mag x := by rw [mag,mag,N.symmetric]

theorem mag_shift {x : V} (hx : x ∈ L.rational) (m : M) :
    N.mag (x + half (L.ι m)) ≤ N.size x := by
  rw [N.mag_eq (L.rational.add_mem hx (L.rational_half (L.rational_period m)))
    (show L.proj (x + half (L.ι m)) = L.proj (x + half (L.ι (L.rep (L.code m)))) by
      rw [map_add,map_add,L.half_code])]
  exact Finset.le_sup' (fun t => N.mag (x+half (L.ι (L.rep t)))) (Finset.mem_univ _)

theorem mag_le {x : V} (hx : x ∈ L.rational) : N.mag x ≤ N.size x := by
  simpa using N.mag_shift hx 0

theorem size_shift_le {x : V} (hx : x ∈ L.rational) (m : M) :
    N.size (x + half (L.ι m)) ≤ N.size x := by
  obtain ⟨b,hb⟩ := N.attain (x+half (L.ι m))
  rw [hb,add_assoc,← half_add,← map_add]
  exact N.mag_shift hx _

theorem size_shift {x : V} (hx : x ∈ L.rational) (m : M) :
    N.size (x + half (L.ι m)) = N.size x := by
  refine le_antisymm (N.size_shift_le hx _) ?_
  have h := N.size_shift_le (L.rational.add_mem hx (L.rational_half (L.rational_period m))) (-m)
  rwa [map_neg,half_neg,add_neg_cancel_right] at h

theorem size_eq {x y : V} (hx : x ∈ L.rational) (e : L.proj x = L.proj y) :
    N.size x = N.size y := by
  rw [eq_comm,← sub_eq_zero,← map_sub,L.proj_zero] at e
  obtain ⟨m,hm⟩ := e
  have h := N.size_shift hx (m+m)
  rwa [map_add,half_twice,hm,add_sub_cancel,eq_comm] at h

theorem size_neg {x : V} (hx : x ∈ L.rational) : N.size (-x) = N.size x := by
  have le {y : V} (hy : y ∈ L.rational) : N.size (-y) ≤ N.size y := by
    obtain ⟨m,e⟩ := N.attain (-y)
    rw [e,← N.mag_neg,neg_add,neg_neg,← half_neg,← map_neg]
    exact N.mag_shift hy _
  exact le_antisymm (le hx) (by simpa using le (L.rational.neg_mem hx))

theorem mag_unit : ∃ m, N.mag (half (L.ι m)) = 1 := by
  obtain ⟨x,hx,h⟩ := N.unit
  rw [← map_nsmul,two_smul,L.proj_zero] at hx
  obtain ⟨m,hm⟩ := hx
  exact ⟨m,by rw [mag,hm,half_twice,h,map_one]⟩

variable (h₂ : O.valuation 2 = 1)
include h₂

theorem size_le {x : V} (hx : x ∈ L.rational) : N.size x ≤ 1 := by
  obtain ⟨m,h⟩ := N.attain x
  rw [h]
  exact N.integral h₂ (L.rational.add_mem hx (L.rational_half (L.rational_period m)))

theorem size_one {x : V} (hx : x ∈ L.rational) :
    N.size x = 1 ↔ N.good x := by
  constructor
  · intro e
    obtain ⟨m,h⟩ := N.attain x
    exact ⟨hx,m,red_ne (h.symm.trans e)⟩
  · rintro ⟨_,m,hm⟩
    apply le_antisymm (N.size_le h₂ hx)
    exact (not_lt.mp (mt (N.value_zero h₂
      (L.rational.add_mem hx (L.rational_half (L.rational_period m)))).mpr hm)).trans (N.mag_shift hx m)

theorem size_zero : N.size 0 = 1 := (N.size_one h₂ L.rational.zero_mem).mpr N.good_zero

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.size_one
