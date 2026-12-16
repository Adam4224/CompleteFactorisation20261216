module

public import BitGenusCMResidue

@[expose] public section

/-! Specialize the Riemann identity at rational arguments. The reduction
is nonzero, symmetric and has a well-defined zero set on torsion. -/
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

theorem rational_s {z : Four} (hz : ∀ i, z i ∈ L.rational) : s z ∈ L.rational :=
  L.rational_half (L.rational.sum_mem (fun i _ => hz i))

theorem rational_r {z : Four} (hz : ∀ i, z i ∈ L.rational) (m : M) (i : Fin 4) :
    r z (L.ι m) i ∈ L.rational :=
  L.rational.add_mem (L.rational.sub_mem (hz i) (rational_s hz)) (L.rational_half (L.rational_period m))

namespace Normalized
variable (N : L.Normalized O)

def value (z : V) : κ O := red O (N.f.unitary z)

theorem value_neg (z : V) : N.value (-z) = N.value z := congrArg (red O) (N.symmetric z)

theorem value_unit : ∃ z, (2:ℕ) • L.proj z = 0 ∧ N.value z = 1 := by
  obtain ⟨z,hz,h⟩ := N.unit
  exact ⟨z,hz,by rw [value,h,red_one]⟩

variable (h₂ : O.valuation 2 = 1)
include h₂

theorem value_period {z : V} (hz : z ∈ L.rational) (m : M) :
    N.value (z+L.ι m) = red O (L.χ N.char m) * red O (phase (L.ι m) z) * N.value z := by
  have u : O.valuation (L.χ N.char m) = 1 :=
    val_root O ⟨2,by decide,by rw [sq,L.χ_sq]⟩
  have v := val_phase O (L.rational_period m) hz
  have w : O.valuation (L.χ N.char m * phase (L.ι m) z) ≤ 1 := by rw [map_mul,u,v,mul_one]
  rw [value,value,N.f.unitary_period,red_mul w (N.integral h₂ hz),red_mul u.le v.le]

theorem value_zero {z : V} (hz : z ∈ L.rational) :
    N.value z = 0 ↔ O.valuation (N.f.unitary z) < 1 := red_eq_zero (N.integral h₂ hz)

theorem zero_congr {z w : V} (hz : z ∈ L.rational) (e : L.proj z = L.proj w) :
    N.value z = 0 ↔ N.value w = 0 := by
  have hw : w ∈ L.rational := by
    rw [L.rational_iff,← e]
    exact (L.rational_iff _).mp hz
  rw [N.value_zero h₂ hz,N.value_zero h₂ hw,val_congr N.f O hz e]

theorem val_P {z : Four} (hz : ∀ i, z i ∈ L.rational) : O.valuation (P N.f z) ≤ 1 :=
  val_prod _ (fun i => N.integral h₂ (hz i))

theorem red_P {z : Four} (hz : ∀ i, z i ∈ L.rational) :
    red O (P N.f z) = ∏ i, N.value (z i) :=
  red_prod _ (fun i => N.integral h₂ (hz i))

theorem val_T {z : Four} (hz : ∀ i, z i ∈ L.rational) (m : M) :
    O.valuation (T N.f z m) ≤ 1 := by
  rw [T,map_mul,val_phase O (L.rational_period m) (rational_s hz),one_mul]
  exact N.val_P h₂ (rational_r hz m)

theorem riemann :
    ∃ c : κ O, c ^ 2 = 16 ∧ ∀ (z : Four), (∀ i, z i ∈ L.rational) →
      ∑ t, red O (phase (L.ι (L.rep t)) (s z)) *
        ∏ i, N.value (r z (L.ι (L.rep t)) i) = c * ∏ i, N.value (z i) := by
  obtain ⟨c,hc,add⟩ := addition N.f N.nonzero
  have cv := val_c h₂ hc
  refine ⟨red O c,?_,fun z hz => ?_⟩
  · rw [← red_pow cv.le,hc]
    exact_mod_cast red_nat O 16
  have e := congrArg (red O) (add z)
  rw [G,red_sum _ (fun t => N.val_T h₂ hz (L.rep t)),red_mul cv.le (N.val_P h₂ hz),
    N.red_P h₂ hz] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro t _
  rw [T,red_mul (val_phase O (L.rational_period _) (rational_s hz)).le
    (N.val_P h₂ (rational_r hz _)),N.red_P h₂ (rational_r hz _)]

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.riemann
