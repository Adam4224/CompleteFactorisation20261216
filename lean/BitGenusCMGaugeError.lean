module

public import BitGenusCMGaugePeriods

@[expose] public section

/-! A bound without division by the theta value at the point of interest. -/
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


variable {N} {x y v : V} {μ : O.ValueGroup}
variable (h : N.Tests v μ) (T : N.Frame)
include h T

theorem Tests.error (hx : x ∈ L.rational) :
    O.valuation (N.d v x - N.G v x * N.f.unitary x) ≤ μ := by
  obtain ⟨w,hw,hw₂,u,d⟩ := N.center v
  obtain ⟨A,e⟩ := T.rep v (L.rational.add_mem hx hw)
  have a := N.twisted T.two hx hw
  have b := A.opp.twist T.two
  have q := h.pad T.two ((a.mul b).level (add_neg_cancel _)) 6 rfl
  rw [a.hol.D_mul b.hol,N.twin_grad,N.twin_zero,A.opp.grad,A.log_opp,u,d,
    show (N.d v x * 1 + N.f.unitary x * 0) * A.opp.func 0 +
      N.f.unitary x * 1 * (A.opp.func 0 * -A.log v) =
      (N.d v x - A.log v * N.f.unitary x) * A.opp.func 0 by ring,
    map_mul,A.opp.unit,mul_one,← e] at q
  have r := h.G_tor T hw hw₂
  rw [Nat.cast_ofNat,T.two,one_mul] at r
  have s := O.valuation.map_sub_le r (h.G_add T hx hw)
  rw [show N.G v w - (N.G v x + N.G v w - N.G v (x+w)) =
    N.G v (x+w) - N.G v x by ring] at s
  rw [show N.d v x - N.G v x * N.f.unitary x =
    N.d v x - N.G v (x+w) * N.f.unitary x + (N.G v (x+w) - N.G v x) * N.f.unitary x by ring]
  apply O.valuation.map_add_le q
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (N.integral T.two hx) zero_le).trans (by rw [mul_one]; exact s)

omit h in
theorem Tests.zero (hz : N.Tests v 0) (hx : x ∈ L.rational) : N.d v x = 0 := by
  obtain ⟨n,hn,e⟩ := (L.rational_iff _).mp hx
  have a := le_antisymm (hz.G_tor T hx e) zero_le
  have b : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← map_mul,Valuation.zero_iff,mul_eq_zero,or_iff_right b] at a
  have c := le_antisymm (hz.error T hx) zero_le
  rwa [a,zero_mul,sub_zero,Valuation.zero_iff] at c

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Tests.zero
