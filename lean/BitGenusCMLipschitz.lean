module

public import BitGenusCMShiftPowers

@[expose] public section

/-! The level-sixteen metric controls all even levels, with a strict improvement for sections reducing to zero. -/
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

open Precision
variable {μ : O.ValueGroup} {z : Q L} {P : V → ℂ}


theorem sum_control {I : Type} [Fintype I] [Nonempty I] (c : I → ℂ) (H : I → V → ℂ)
    (e : ∀ z, F z = ∑ i, c i * H i z) (x : V) (a : ℂ) :
    ∃ i, O.valuation (F x - a * F 0) ≤ O.valuation (c i) * O.valuation (H i x - a * H i 0) := by
  obtain ⟨t,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => O.valuation (c i * (H i x - a * H i 0))) Finset.univ_nonempty
  refine ⟨t,?_⟩
  rw [← map_mul,show F x - a * F 0 = ∑ i, c i * (H i x - a * H i 0) by
    rw [e,e,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  exact O.valuation.map_sum_le hm

namespace Vicinity
variable (h : Vicinity N P z μ)
include h

theorem waves [NeZero k] (hk : Even k) (t : Digits k) (e : 2*m = k^2) :
    O.valuation (N.wave k t z.val - P z.val ^ m * N.wave k t 0) ≤ μ := by
  let b := L.nth k t
  let y : Q L := ⟨L.divide k b,L.rational_divide _⟩
  obtain ⟨g,a,add,per,s,r⟩ := h.iterated
  have sm : g y ^ k = 1 := by
    have u (n : ℕ) : g (n • y) = g y ^ n := by
      induction n with
      | zero => simpa using per 0
      | succ n ih => rw [succ_nsmul,add,ih,pow_succ]
    rw [← u,show k • y = L.period b from Subtype.ext (L.divide_mul (NeZero.ne k) b),per]
  have w := r k y
  rw [← e,pow_mul,s,sm,mul_one] at w
  have g₁ := N.wave_level h.frame.two hk t
  apply (Precision.eq μ (g₁.bound _ z.property)
    (val_mul (pow_bound h.unit.le m) (g₁.bound _ L.rational.zero_mem))).mp
  rw [Precision.mul μ (pow_bound h.unit.le m) (g₁.bound _ L.rational.zero_mem),
    power μ h.unit.le]
  simpa [Normalized.wave,τ,shift,y,b] using w

theorem control (lev : L.Level O (2*m) F) :
    O.valuation (F z.val - P z.val ^ m * F 0) ≤ μ ∧
    (0 < μ → L.Vanishes O F → O.valuation (F z.val - P z.val ^ m * F 0) < μ) := by
  obtain ⟨k,r,hk,ev,uk,d⟩ := bigger h.frame.two (show Even (2*m) from even_two_mul m)
  let := NeZero.mk hk
  have l := lev.mul (h.level.pow r)
  rw [d] at l
  obtain ⟨c,hc,sc,e⟩ := N.expansion ev uk l
  obtain ⟨i,hi⟩ := sum_control (O := O) c (N.wave k) e z.val (P z.val ^ (m+r))
  have a := h.waves ev i (show 2*(m+r) = k^2 by omega)
  rw [h.origin,one_pow,mul_one,pow_add,mul_right_comm _ (P z.val ^ r) (F 0),
    ← sub_mul,map_mul,map_pow,h.unit,one_pow,mul_one] at hi
  rw [pow_add] at a
  have b := hi.trans (mul_le_mul_of_nonneg_left a zero_le)
  refine ⟨b.trans ((mul_le_mul_of_nonneg_right (hc i) zero_le).trans (one_mul μ).le),
    fun pos van => ?_⟩
  have u := sc (fun x hx => val_lt_mul (van _ hx) ((h.level.pow r).bound _ hx)) i
  exact b.trans_lt (by simpa using mul_lt_mul_of_pos_right u pos)

end Vicinity

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Vicinity.control
