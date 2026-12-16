module

public import BitGenusCMSize

@[expose] public section

/-! Multiplicative parallelogram inequalities. One comes from testing
against a unit half-period, the other from interchanging the two pairs. -/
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

def prodMag (x y : V) := N.mag (x+y) * N.mag (x-y)

theorem prod_comm (x y : V) : N.prodMag x y = N.prodMag y x := by
  rw [prodMag,prodMag,add_comm,← neg_sub x y,N.mag_neg]

theorem prod_neg (x y : V) : N.prodMag (-x) y = N.prodMag x y := by
  rw [prodMag,prodMag,show -x+y = -(x-y) by abel,show -x-y = -(x+y) by abel,
    N.mag_neg,N.mag_neg,mul_comm]

theorem prod_zero (x : V) : N.prodMag x 0 = N.mag x ^ 2 := by simp [prodMag,sq]

theorem prod_half {x : V} (hx : x ∈ L.rational) (m : M) :
    N.prodMag x (half (L.ι m)) ≤ N.size x ^ 2 := by
  rw [prodMag,sub_eq_add_neg,← half_neg,← map_neg,sq]
  exact mul_le_mul (N.mag_shift hx _) (N.mag_shift hx _) zero_le zero_le

theorem val_block (u v x y : V) :
    O.valuation (P N.f (block u v x y)) = N.prodMag u x * N.prodMag v y := by
  rw [P,Fin.prod_univ_four,map_mul,map_mul,map_mul,prodMag,prodMag,← mul_assoc]
  rfl

variable (h₂ : O.valuation 2 = 1)
include h₂

theorem four_bound {u v : V} (hu : u ∈ L.rational) (hv : v ∈ L.rational)
    (x y : V) (d : O.ValueGroup)
    (h : ∀ m, N.prodMag (v-half (L.ι m)) x * N.prodMag (u-half (L.ι m)) y ≤ d) :
    N.prodMag u x * N.prodMag v y ≤ d := by
  obtain ⟨c,hc,add⟩ := addition N.f N.nonzero
  rw [← val_block,← one_mul (O.valuation _),← val_c h₂ hc,← map_mul,← add,G]
  apply O.valuation.map_sum_le
  intro t _
  rw [T,map_mul,block_s,val_phase O (L.rational_period _) (L.rational.add_mem hu hv),one_mul,
    block_r,val_block,prod_neg,prod_neg]
  exact h _

theorem upper {x y : V} (hx : x ∈ L.rational) (hy : y ∈ L.rational) :
    N.prodMag x y ≤ N.size x ^ 2 * N.size y ^ 2 := by
  obtain ⟨m,hm⟩ := N.mag_unit
  have e : N.prodMag (half (L.ι m)) 0 = 1 := by rw [prod_zero,hm,one_pow]
  rw [← mul_one (N.prodMag x y),← e]
  apply N.four_bound h₂ hx (L.rational_half (L.rational_period m)) y 0
  intro b
  rw [prod_zero,prod_comm,← half_sub,← map_sub,sub_eq_add_neg x,← half_neg,← map_neg,mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ zero_le (N.mag_shift hx _) 2) (N.prod_half hy _) zero_le zero_le

theorem lower {x y : V} (hx : x ∈ L.rational) (hy : y ∈ L.rational) :
    N.size x ^ 2 * N.size y ^ 2 ≤ N.size (x+y) * N.size (x-y) := by
  obtain ⟨m,hm⟩ := N.attain x
  obtain ⟨b,hb⟩ := N.attain y
  rw [hm,hb,← prod_zero,← prod_zero,prod_comm N (y+_)]
  apply N.four_bound h₂ (L.rational.add_mem hx (L.rational_half (L.rational_period m)))
    L.rational.zero_mem 0 (y+half (L.ι b))
  intro a
  rw [prod_zero,zero_sub,N.mag_neg]
  have e : N.mag (half (L.ι a)) ^ 2 ≤ 1 := pow_le_one₀ zero_le (N.bound _ (L.half_period _))
  refine (mul_le_mul_of_nonneg_right e zero_le).trans ?_
  rw [one_mul,prodMag,
    show x + half (L.ι m) - half (L.ι a) + (y+half (L.ι b)) =
      x+y + half (L.ι (m-a+b)) by rw [map_add,map_sub,half_add,half_sub]; abel,
    show x + half (L.ι m) - half (L.ι a) - (y+half (L.ι b)) =
      x-y + half (L.ι (m-a-b)) by rw [map_sub,map_sub,half_sub,half_sub]; abel]
  exact mul_le_mul (N.mag_shift (L.rational.add_mem hx hy) _) (N.mag_shift (L.rational.sub_mem hx hy) _) zero_le zero_le

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.lower
