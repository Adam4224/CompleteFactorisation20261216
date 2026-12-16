module

public import BitGenusCMAdjustment

@[expose] public section

/-! A Frobenius-stable symmetric theta support on the rational period quotient. -/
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


namespace Similitude
variable {p : ℕ} (S : L.Similitude p)

theorem solution {m : M} (odd : Odd p)
    (ratio : ∀ b, S.signs ε b = L.χ ε b ^ p * phase (L.ι b) (L.ι m))
    (dual : ∀ x, S.A (S.B x) = (p:ℂ) • x) :
    ∃ w, L.proj (S.A (half (L.ι w) - half (L.ι m))) = L.proj (half (L.ι w)) := by
  obtain ⟨w,hw⟩ := S.solve_signs odd ratio
  let d := L.ι w - S.B (L.ι w) - L.ι m
  have e (b : M) : phase (L.ι b) d = 1 := by
    unfold d
    rw [sub_eq_add_neg,phase_add',phase_neg',sub_eq_add_neg,phase_add',phase_neg',← S.phase_adj,
      S.onPeriod_eq,hw,map_sub,sub_eq_add_neg,phase_add,phase_neg]
    exact mul_inv_cancel₀ (mul_ne_zero (phase_ne _ _) (inv_ne_zero (phase_ne _ _)))
  have h := (L.self_dual (half d)).mpr fun b => (L.phase_full _ _).mp (by
    rw [sq,← phase_add',twice_half,e])
  obtain ⟨b,hb⟩ := h
  have eq : half (L.ι w) - half (L.ι m) = S.B (half (L.ι w)) + L.ι b := by
    rw [hb]
    unfold d
    rw [half_sub,half_sub,show S.B (half (L.ι w)) = half (S.B (L.ι w)) by rw [half,half,map_smul]]
    abel
  obtain ⟨r,hr⟩ := odd
  refine ⟨w,?_⟩
  rw [eq,map_add,dual,S.onPeriod_eq,map_add,L.proj_period,add_zero,Nat.cast_smul_eq_nsmul,
    map_nsmul,hr,succ_nsmul,mul_comm,mul_smul,L.half_period,smul_zero,zero_add]

theorem invariant [Fact p.Prime] [CharP (κ O) p] (T : N.Frame) (hp : O.valuation p < 1)
    (large : 8100 ≤ p) (h : N.Contract S) (dual : ∀ x, S.A (S.B x) = (p:ℂ) • x) :
    ∃ w, ∀ z ∈ L.rational, N.value (S.A z + half (L.ι w)) = 0 ↔ N.value (z+half (L.ι w)) = 0 := by
  obtain ⟨m,a,ha,ratio,e⟩ := S.comparison T hp large h dual
  have prime := (Fact.out : p.Prime)
  obtain ⟨w,hw⟩ := S.solution (prime.odd_of_ne_two (by omega)) ratio dual
  refine ⟨w,fun z hz => ?_⟩
  have hx := L.rational.add_mem hz (L.rational.sub_mem (L.rational_half (L.rational_period w))
    (L.rational_half (L.rational_period m)))
  have r := S.zero_equiv a ha prime.pos m e hx
  rw [add_assoc,sub_add_cancel] at r
  refine Iff.trans ?_ r
  apply N.zero_congr T.two (L.rational.add_mem (linear_rat _ S.period hz)
    (L.rational_half (L.rational_period w)))
  rw [map_add S.A,map_add,map_add,hw]
end Similitude

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.invariant
