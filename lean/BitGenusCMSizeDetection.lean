module

public import BitGenusCMDoubling

@[expose] public section

/-! The higher level detection argument with a quantitative bound. -/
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

variable {k : ℕ} [NeZero k]

theorem detect_size {F : V → ℂ} (hk : Even k) (uk : O.valuation k = 1) (an : Hol F)
    (fix : L.Fixed k F) (h : L.Bounded O F) {z : V} (hz : z ∈ L.rational) :
    ∃ m : M, O.valuation (F z) ≤ N.mag (z+L.divide k m) := by
  let G (m : M) := τ (-L.divide k m) F
  have bd (m) : L.Bounded O (G m) :=
    h.translate (L.rational.neg_mem (L.rational_divide _))
  let term (t : Digits k) := τ (L.divide k (L.nth k t)) (L.project k N.char (G (L.nth k t))) z
  have eq : (∑ t, term t) = (k:ℂ)^4 * F z := L.inversion _ _ _
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ (fun t => O.valuation (term t))
    Finset.univ_nonempty
  have le := O.valuation.map_sum_le (f := term) ht
  rw [eq,map_mul,map_pow,uk,one_pow,one_mul] at le
  let m := L.nth k t
  obtain ⟨c,vc,e⟩ := N.project_scalar hk (an.translate _) (L.fixed_translate fix m) (bd m)
  refine ⟨m,le.trans ?_⟩
  change O.valuation (τ (L.divide k m) (L.project k N.char (G m)) z) ≤ _
  rw [translate_val (L.rational_divide _) hz,e,map_mul]
  exact (mul_le_mul_of_nonneg_right vc zero_le).trans (by rw [one_mul]; exact le_rfl)

theorem size_fixed (h₂ : O.valuation 2 = 1) {F : V → ℂ} (hk : Even k)
    (uk : O.valuation k = 1) (an : Hol F) (fix : L.Fixed k F) (h : L.Bounded O F)
    {z : V} (hz : z ∈ L.rational) (r : ℕ) (hr : k ≤ 2^r) :
    O.valuation (F z) ^ (4^r) ≤ N.size (k • z) := by
  obtain ⟨m,hm⟩ := N.detect_size hk uk an fix h hz
  have hw := L.rational.add_mem hz (L.rational_divide (k := k) m)
  have g := N.bound_dyadic h₂ hw r hr
  rw [smul_add,L.divide_mul (NeZero.ne k),N.size_eq
    (L.rational.add_mem (L.rational.nsmul_mem hz k) (L.rational_period m))
    (show L.proj (k • z+L.ι m) = L.proj (k • z) by rw [map_add,proj_period,add_zero])] at g
  exact (pow_le_pow_left₀ zero_le (hm.trans (N.mag_le hw)) _).trans g

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.size_fixed
