module

public import BitGenusCMFrobeniusShift

@[expose] public section

/-! Strict contraction at the ordinary prime, first for powers and then for every translated coordinate. -/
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


theorem power_shrink {p : ℕ} [CharP (κ O) p] {a b : ℂ}
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1)
    (pos : 0 < μ) (small : μ < 1) (d : O.valuation (a-b) ≤ μ) :
    O.valuation (a^p-b^p) < μ := by
  have eq : red O a = red O b := by
    rw [← sub_eq_zero,← red_sub ha hb,red_eq_zero (O.valuation.map_sub_le ha hb)]
    exact d.trans_lt small
  have c (i : ℕ) := val_mul (pow_bound ha i) (pow_bound hb (p-1-i))
  have l := O.valuation.map_sum_le (s := Finset.range p) (fun i _ => c i)
  have v := red_sum (Finset.range p) c
  have ne : O.valuation (∑ i ∈ Finset.range p, a^i * b^(p-1-i)) < 1 := by
    rw [← red_eq_zero l,v]
    simp only [red_mul (pow_bound ha _) (pow_bound hb _),red_pow ha,red_pow hb,eq,
      geom_sum₂_self,CharP.cast_eq_zero (κ O) p,zero_mul]
  rw [← geom_sum₂_mul,map_mul]
  exact (mul_le_mul_of_nonneg_left d zero_le).trans_lt (by simpa using mul_lt_mul_of_pos_right ne pos)

theorem strict_times {a b : ℂ} (ha : O.valuation a ≤ 1) (hb : O.valuation b < μ) :
    O.valuation (a*b) < μ := (val_mul' ha le_rfl).trans_lt hb

namespace Similitude.Lift
variable {p : ℕ} [CharP (κ O) p] {S : L.Similitude p}
variable (l : Lift N S) (h : Vicinity N P z μ)
include l h

theorem shrink_wave (pos : 0 < μ) (small : μ < 1) (t : Digits 4) :
    O.valuation (N.wave 4 t (S.A z.val) - P z.val ^ (8*p) * N.wave 4 t 0) < μ := by
  obtain ⟨d,G,hd,g,e⟩ := l.wave t
  have f := N.wave_level h.frame.two (by decide : Even 4) t
  have u : L.Level O (2*8) G := g
  have v : L.Level O (2*(8*p)) (fun x => N.wave 4 t (S.A x)) := by
    rw [show 2*(8*p) = p*4^2 by ring]
    exact f.pull S
  have b : L.Level O (2*(8*p)) (fun x => d * G x ^ p) := by
    rw [← mul_assoc]; exact (g.pow p).scale hd
  have van : L.Vanishes O (fun x => N.wave 4 t (S.A x) - d * G x ^ p) := by
    apply (image_zero (v.minus b).bound).mp
    funext x
    have a := g.bound _ x.property
    change red O (N.wave 4 t (S.A x.val) - d * G x.val ^ p) = 0
    have c : O.valuation (N.wave 4 t (S.A x.val)) ≤ 1 := v.bound _ x.property
    rw [red_sub c (val_mul hd (pow_bound a _)),e _ x.property,red_mul hd (pow_bound a _),
      red_pow a,sub_self]
  have r := (h.control (v.minus b)).2 pos van
  have w := strict_times hd (power_shrink (g.bound _ z.property)
    (val_mul (pow_bound h.unit.le 8) (g.bound _ L.rational.zero_mem))
    pos small (h.control (m := 8) u).1)
  rw [map_zero] at r
  convert O.valuation.map_add_lt r w using 2
  rw [pow_mul,mul_pow]; ring
end Similitude.Lift

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.Lift.shrink_wave
