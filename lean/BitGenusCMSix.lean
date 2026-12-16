module

public import BitGenusCMOdd
public import BitGenusCMTame

@[expose] public section

/-! Six distinguished points of the specialized support and their
pairwise differences, inside the periodic group itself. -/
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


theorem half_code (L : Periods M) (m : M) :
    L.proj (half (L.ι (L.rep (L.code m)))) = L.proj (half (L.ι m)) := by
  obtain ⟨b,hb⟩ := L.code_eq.mp (L.code_rep (L.code m))
  rw [hb,map_add,map_add,half_add,half_twice,map_add,L.proj_period,add_zero]

def halves (L : Periods M) : Characteristic →+ L.Torus where
  toFun t := L.proj (half (L.ι (L.rep t)))
  map_zero' := by simp
  map_add' t u := by
    have e := L.half_code (L.rep t + L.rep u)
    rw [map_add,L.code_rep,L.code_rep,map_add,half_add,map_add] at e
    exact e

theorem halves_injective (L : Periods M) : Function.Injective L.halves := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨b,hb⟩ := (L.proj_zero _).mp ht
  have e : L.rep t = b+b := L.injective (by rw [map_add,hb,twice_half])
  exact (L.code_rep _).symm.trans ((L.code_zero _).mpr ⟨b,e⟩)

theorem halves_image (L : Periods M) (x : L.Torus) :
    (∃ t, L.halves t = x) ↔ (2:ℕ) • x = 0 := by
  constructor
  · rintro ⟨t,rfl⟩; exact L.half_period _
  · obtain ⟨v,rfl⟩ := L.proj_onto x
    rw [← map_nsmul,two_smul,L.proj_zero]
    rintro ⟨m,hm⟩
    exact ⟨L.code m,(L.half_code _).trans (by rw [hm,half_twice])⟩

theorem Normalized.odd_zero {O : ValuationSubring ℂ} (N : L.Normalized O) {t : Characteristic}
    (ht : t ∈ L.oddSet N.char) : N.value (half (L.ι (L.rep t))) = 0 := by
  have h : N.f.unitary (half (L.ι (L.rep t))) = 0 := by
    by_contra nz
    have e : L.q N.char t = 1 := N.f.half_sign N.symmetric _ nz
    rw [mem_odd,e] at ht
    norm_num at ht
  rw [Normalized.value,h,red_zero]

end Periods

open LPPActualPicard LPPWeilBox BitGenusWittCM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}
open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

variable (ord : ¬ (p:ℤ) ∣ b)
include ord

theorem halves_tame (t : Characteristic) :
    ∃ x, points D.choice J x = (surface D J).halves t :=
  tame_two D J ord ((surface D J).half_period _)

def branches : Characteristic →+ A J where
  toFun t := (halves_tame D J ord t).choose
  map_zero' := points_injective D.choice J (by rw [(halves_tame D J ord 0).choose_spec,map_zero,map_zero])
  map_add' t u := points_injective D.choice J (by
    rw [(halves_tame D J ord (t+u)).choose_spec,map_add,map_add,
      (halves_tame D J ord t).choose_spec,(halves_tame D J ord u).choose_spec])

theorem branches_injective : Function.Injective (branches D J ord) := by
  intro t u h
  apply (surface D J).halves_injective
  rw [← (halves_tame D J ord t).choose_spec,← (halves_tame D J ord u).choose_spec]
  exact congrArg (points D.choice J) h

theorem branches_image (x : A J) : (∃ t, branches D J ord t = x) ↔ x+x = 0 := by
  have h (t) : branches D J ord t = x ↔
      (surface D J).halves t = points D.choice J x :=
    (points_injective D.choice J).eq_iff.symm.trans (by
      rw [show points D.choice J (branches D J ord t) = _ from (halves_tame D J ord t).choose_spec])
  simp_rw [h]
  rw [halves_image,two_smul,← map_add,map_eq_zero_iff _ (points_injective D.choice J)]

def odd : Finset Characteristic := (surface D J).oddSet (sectionData D J).char

omit ord in
theorem six : (odd D J).card = 6 := by
  let N := sectionData D J
  exact odd_card (N.f.gauss_four N.symmetric N.nonzero)

theorem forced {t : Characteristic} (ht : t ∈ odd D J) :
    branches D J ord t ∈ support D J :=
  (support_iff D J (x := branches D J ord t) (z := half ((surface D J).ι ((surface D J).rep t)))
    (halves_tame D J ord t).choose_spec.symm).mpr ((sectionData D J).odd_zero ht)

theorem proper : support D J ≠ Set.univ := by
  obtain ⟨z,hz,unit⟩ := (sectionData D J).value_unit
  obtain ⟨x,hx⟩ := tame_two D J ord hz
  intro h
  have m : x ∈ support D J := h.symm ▸ Set.mem_univ _
  exact one_ne_zero (unit.symm.trans ((support_iff D J hx.symm).mp m))

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.forced
