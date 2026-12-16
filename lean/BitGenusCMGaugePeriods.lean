module

public import BitGenusCMGauge

@[expose] public section

/-! Control of the logarithmic derivative on periods and torsion. -/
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

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)


theorem center (v : V) :
    ∃ w ∈ L.rational, (2:ℕ) • L.proj w = 0 ∧ N.f.unitary w = 1 ∧ N.d v w = 0 := by
  obtain ⟨w,hw,u⟩ := N.unit
  refine ⟨w,(L.rational_iff _).mpr ⟨2,by decide,hw⟩,hw,u,?_⟩
  rw [← map_nsmul,two_smul,L.proj_zero] at hw
  obtain ⟨m,hm⟩ := hw
  have e : -w+L.ι m = w := by rw [hm]; abel
  have a := N.f.unitary_period (-w) m
  rw [e,u,N.symmetric,u,mul_one] at a
  have b : N.d v (-w+L.ι m) = _ := theta_period N.f m (-w) v
  change _ = _ * N.d v (-w) at b
  rw [e,← a,one_mul,d_neg] at b
  linear_combination b / 2

variable {N} {x y v : V} {μ : O.ValueGroup}
variable (h : N.Tests v μ) (T : N.Frame)
include h T

theorem Tests.G_period (m : M) : O.valuation (N.G v (L.ι m)) ≤ μ := by
  obtain ⟨w,hw,_,u,d⟩ := N.center v
  have u' : N.mag (-w+L.ι m) = 1 := by
    rw [mag,val_period N.f O (L.rational.neg_mem hw),N.symmetric,u,map_one]
  let A : N.Split (L.ι m) := ⟨w,-w+L.ι m,hw,L.rational.add_mem (L.rational.neg_mem hw)
    (L.rational_period m),by rw [mag,u,map_one],u',by abel⟩
  have e := h.G_sub T (L.rational_period m) A
  have d' : N.d v (-w+L.ι m) = 0 := by
    unfold Normalized.d
    rw [theta_period]
    change _ * N.d v (-w) = _
    rw [d_neg,d,neg_zero,mul_zero]
  simpa only [A,Split.log,slope,d,d',zero_div,add_zero,sub_zero] using e

theorem Tests.G_nsmul (hx : x ∈ L.rational) (n : ℕ) :
    O.valuation (n * N.G v x - N.G v (n • x)) ≤ μ := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,zero_smul,zero_sub,Valuation.map_neg,map_zero]
      using h.G_period T 0
  | succ n ih =>
    have a := O.valuation.map_add_le ih (h.G_add T (L.rational.nsmul_mem hx n) hx)
    rw [Nat.cast_succ,add_mul,one_mul,succ_nsmul,show (n:ℂ) * N.G v x + N.G v x -
      N.G v (n • x + x) = (n * N.G v x - N.G v (n • x)) +
      (N.G v (n • x) + N.G v x - N.G v (n • x + x)) by ring]
    exact a

theorem Tests.G_tor (hx : x ∈ L.rational) {n : ℕ} (e : n • L.proj x = 0) :
    O.valuation n * O.valuation (N.G v x) ≤ μ := by
  rw [← map_nsmul,L.proj_zero] at e
  obtain ⟨m,hm⟩ := e
  have a := h.G_period T m
  rw [hm] at a
  have b := O.valuation.map_add_le (h.G_nsmul T hx n) a
  rw [sub_add_cancel,map_mul] at b
  exact b

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Tests.G_tor
