module

public import BitGenusCMNoIsolated

@[expose] public section

/-! Balanced products of four theta values are linear forms in the projective coordinates. -/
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

namespace Normalized
variable (N : L.Normalized O)


open Projective
variable {N}
namespace Frame
variable (T : N.Frame)

include T
theorem linear4 (h : L.Level O 4 F) : Rep N.coord 1 (L.image O F) := by
  obtain ⟨c,hc,_,e⟩ := N.expansion (by decide : Even 2)
    (by simpa using T.two : O.valuation (2:ℕ) = 1) h
  refine ⟨_,Form.sum Finset.univ (fun t => (Form.coord (L.nth 2 t)).scalar (red O (c t))),
    fun x => ?_⟩
  have b (t) : O.valuation (N.wave 2 t x.val) ≤ 1 :=
    (square_basis_level N T.two (by decide : Even 2) _).bound _ x.property
  change red O (F x.val) = _
  rw [e,red_sum _ (by
    intro t; rw [map_mul]; exact (mul_le_mul_of_nonneg_right (hc _) zero_le).trans
      (by rw [one_mul]; exact b _))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [red_mul (hc t) (b t),N.coord_tau T]
  simp only [wave,divide,Nat.cast_ofNat,two_smul,half]

theorem quartet (a : Q L) : Rep N.coord 1 (fun x =>
    N.valQ x * N.valQ (x+a) * N.valQ (x+a) * N.valQ (x-(a+a))) := by
  let b := -(a.val+a.val)
  have hb : b ∈ L.rational := L.rational.neg_mem (L.rational.add_mem a.property a.property)
  have v := ((N.twisted T.two (L.rational.zero_mem) a.property).mul
    (N.twisted T.two a.property hb)).level (by unfold b;abel)
  convert T.linear4 v using 1
  funext x
  let A := N.f.unitary
  have e : N.twin 0 a.val x.val * N.twin a.val b x.val =
      A x.val * A (x.val+a.val) * A (x.val+a.val) * A (x.val+b) := by
    simp only [twin,shift,pow_one,phase_zero,one_mul,add_zero,A,b,phase_neg,phase_add]
    field_simp [phase_ne]
  have u := N.integral T.two x.property
  have w := N.integral T.two (L.rational.add_mem x.property a.property)
  have t := N.integral T.two (L.rational.add_mem x.property hb)
  have m {z y} (p : O.valuation z ≤ 1) (q : O.valuation y ≤ 1) : O.valuation (z*y) ≤ 1 :=
    by rw [map_mul]; exact (mul_le_mul_of_nonneg_right p zero_le).trans (by rwa [one_mul])
  unfold Periods.image
  simp only [e,A]
  rw [red_mul (m (m u w) w) t,red_mul (m u w) w,red_mul u w]
  rfl
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.quartet
