module

public import BitCMReduce

@[expose] public section

/-! Excluding a constant image at a singular point using the changes
of scale under duplication and tripling. -/
noncomputable section
namespace BitCMNode
open BitGenusCM BitCMReduce
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {O : ValuationSubring ℂ}

theorem shifted {a b x y z r : ℂ} (root : r^3 + a*r + b = 0)
    (dbl : 4*(x^3+a*x+b)*y = (x^2-a)^2-8*b*x)
    (sum : (y-x)^2*(z+x) = 2*(y+x)*(y*x+a)+4*b)
    (prod : (y-x)^2*x*z = (y*x-a)^2-4*b*(y+x)) :
    let U := x-r
    let V := y-r
    let W := z-r
    let d := 3*r^2+a
    4*U*(U^2+3*r*U+d)*V = (U^2-d)^2 ∧
      (V-U)^2 * U * W = (V*U-d)^2 := by
  dsimp only
  have br : b = -(r^3+a*r) := by linear_combination root
  subst b
  constructor
  · linear_combination dbl
  · linear_combination prod - r*sum

theorem impossible {U V W d e : ℂ} (four : O.valuation 4 = 1)
    (eu : O.valuation e = 1) (h : O.valuation U < 1) (nz : U ≠ 0)
    (v : O.valuation V = O.valuation U) (w : O.valuation W = O.valuation U)
    (dbl : 4*U*(U^2+e*U+d)*V = (U^2-d)^2)
    (prod : (V-U)^2 * U * W = (V*U-d)^2) : False := by
  let ρ := O.valuation U
  have pos : 0 < ρ := lt_of_le_of_ne zero_le ((map_ne_zero O.valuation).mpr nz).symm
  have hsquare : ρ^2 < ρ := by rw [sq]; exact mul_lt_of_lt_one_left pos h
  have vu : O.valuation (V-U) ≤ ρ := (O.valuation.map_sub _ _).trans (max_le v.le le_rfl)
  have t : O.valuation (V*U-d) ≤ ρ^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le
    rw [← map_pow, ← prod, map_mul, map_mul, map_pow,w]
    calc
      _ ≤ ρ^2 * ρ * ρ := by gcongr
      _ = _ := by rw [mul_assoc, ← sq, pow_two (ρ^2)]
  have dd : O.valuation d ≤ ρ^2 := by
    rw [← sub_sub_cancel (V*U) d]
    apply (O.valuation.map_sub _ _).trans
    rw [map_mul,v,sq]
    exact max_le le_rfl (by simpa only [sq] using t)
  have sum : O.valuation (U^2+e*U+d) = ρ := by
    rw [add_right_comm]
    have small := (O.valuation.map_add (U^2) d).trans
      (max_le (show O.valuation (U^2) ≤ ρ^2 by rw [map_pow]) dd)
    have main : O.valuation (e*U) = ρ := by rw [map_mul,eu,one_mul]
    exact (O.valuation.map_add_eq_of_lt_right (small.trans_lt (hsquare.trans_eq main.symm))).trans main
  have bound := (O.valuation.map_sub (U^2) d).trans
    (max_le (show O.valuation (U^2) ≤ ρ^2 by rw [map_pow]) dd)
  have lower : ρ^2 * ρ ≤ (ρ^2)^2 := by
    calc
      _ = O.valuation (4*U*(U^2+e*U+d)*V) := by
        rw [map_mul,map_mul,map_mul,four,one_mul,sum,v,pow_two]
      _ = O.valuation (U^2-d)^2 := by rw [dbl,map_pow]
      _ ≤ _ := by gcongr
  rw [pow_two (ρ^2)] at lower
  exact (not_le.mpr hsquare) ((mul_le_mul_iff_right₀ (pow_pos pos 2)).mp lower)

end BitCMNode
