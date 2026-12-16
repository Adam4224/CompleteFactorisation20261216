module

public import BitGenusCMAllPoints
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

/-! The residue field of the common valuation is algebraically closed. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}


open Polynomial

theorem residue_closed (O : ValuationSubring ℂ) : IsAlgClosed (κ O) := by
  apply IsAlgClosed.of_exists_root
  intro p m h
  let f := IsLocalRing.residue O
  obtain ⟨q,rfl,e,u⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts (f := f) p).mpr (Polynomial.map_surjective f IsLocalRing.residue_surjective p)) m
  let i := algebraMap O ℂ
  have ne : (q.map i).degree ≠ 0 := by
    rw [u.degree_map]
    exact ne_of_gt ((degree_pos_of_irreducible h).trans_le degree_map_le)
  obtain ⟨z,t⟩ := IsAlgClosed.exists_root _ ne
  have hz : IsIntegral O z := ⟨q,u,by rw [← eval_map]; exact t⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  have hy : q.eval y = 0 := by
    apply (IsFractionRing.injective O ℂ)
    rw [map_zero,← eval₂_at_apply,← eval_map]
    exact t
  exact ⟨f y,by rw [eval_map,eval₂_at_apply,hy,map_zero]⟩

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.residue_closed
