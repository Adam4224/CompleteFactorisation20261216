module

public import BitGenusCMProjector

@[expose] public section

/-! Detect unit values of higher level sections by principal theta
values. The denominator is required to be a unit at the given place. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ} {k : ℕ} [NeZero k]

def Bounded (L : Periods M) (O : ValuationSubring ℂ) (F : V → ℂ) : Prop :=
  ∀ z ∈ L.rational, O.valuation (F z) ≤ 1

theorem translate_val {a z : V} (ha : a ∈ L.rational) (hz : z ∈ L.rational) (F : V → ℂ) :
    O.valuation (τ a F z) = O.valuation (F (z+a)) := by
  rw [τ,map_mul,val_phase O ha (L.rational.neg_mem hz),one_mul]

theorem Bounded.translate {F : V → ℂ} (h : L.Bounded O F) {a : V} (ha : a ∈ L.rational) :
    L.Bounded O (τ a F) := fun z hz => by
  rw [translate_val ha hz]
  exact h _ (L.rational.add_mem hz ha)

theorem Bounded.project {F : V → ℂ} (h : L.Bounded O F) (ε : Characteristic) :
    L.Bounded O (L.project k ε F) := by
  intro z hz
  apply O.valuation.map_sum_le
  intro t _
  have e : O.valuation (L.χ ε (L.nth k t)) = 1 :=
    val_root O ⟨2,by decide,by rw [sq,L.χ_sq]⟩
  rw [map_mul,e,one_mul]
  exact h.translate (L.rational_period _) z hz

namespace Normalized
variable (N : L.Normalized O)

theorem project_scalar {F : V → ℂ} (hk : Even k) (an : Hol F)
    (fix : L.Fixed k F) (h : L.Bounded O F) :
    ∃ c : ℂ, O.valuation c ≤ 1 ∧ ∀ z, L.project k N.char F z = c * N.f.unitary z := by
  obtain ⟨c,e⟩ := proportional_unitary N.f N.nonzero (L.project_Hol N.char an)
    (L.project_transform hk N.char fix)
  obtain ⟨w,hw,hunit⟩ := N.unit
  have le := (h.project (k := k) N.char) w ((L.rational_iff _).mpr ⟨2,by decide,hw⟩)
  rw [e,hunit,mul_one] at le
  exact ⟨c,le,e⟩

theorem detection (h₂ : O.valuation 2 = 1) {F : V → ℂ} (hk : Even k) (uk : O.valuation k = 1) (an : Hol F)
    (fix : L.Fixed k F) (h : L.Bounded O F) {z : V} (hz : z ∈ L.rational)
    (unit : O.valuation (F z) = 1) :
    ∃ m : M, N.value (z+L.divide k m) ≠ 0 := by
  let G (m : M) := τ (-L.divide k m) F
  have bd (m) : L.Bounded O (G m) :=
    h.translate (L.rational.neg_mem (L.rational_divide _))
  let term (t : Digits k) := τ (L.divide k (L.nth k t)) (L.project k N.char (G (L.nth k t))) z
  have bt (t) : O.valuation (term t) ≤ 1 :=
    ((bd _).project N.char).translate (L.rational_divide _) z hz
  have eq : (∑ t, term t) = (k:ℂ)^4 * F z := L.inversion _ _ _
  have ne : red O (∑ t, term t) ≠ 0 := red_ne (by rw [eq,map_mul,map_pow,uk,unit,one_pow,mul_one])
  rw [red_sum _ bt] at ne
  by_contra! vanish
  apply ne
  apply Finset.sum_eq_zero
  intro t _
  let m := L.nth k t
  obtain ⟨c,vc,e⟩ := N.project_scalar hk (an.translate _) (L.fixed_translate fix m) (bd m)
  change red O (phase (L.divide k m) (-z) * L.project k N.char (G m) (z+L.divide k m)) = 0
  rw [e,red_mul (val_phase O (L.rational_divide m) (L.rational.neg_mem hz)).le
    (by rw [← e]; exact (bd m).project _ _ (L.rational.add_mem hz (L.rational_divide _)))]
  have le : O.valuation (N.f.unitary (z+L.divide k m)) ≤ 1 := by
    exact N.integral h₂ (L.rational.add_mem hz (L.rational_divide _))
  rw [red_mul vc le,show red O (N.f.unitary (z+L.divide k m)) = 0 from vanish m,mul_zero,mul_zero]

theorem good_of_fixed (h₂ : O.valuation 2 = 1) {F : V → ℂ} (hk : Even k)
    (uk : O.valuation k = 1) (an : Hol F) (fix : L.Fixed k F) (h : L.Bounded O F)
    {z : V} (hz : z ∈ L.rational) (unit : O.valuation (F z) = 1) :
    N.good (k • z) := by
  obtain ⟨m,hm⟩ := N.detection h₂ hk uk an fix h hz unit
  have ok := N.good_of_value (L.rational.add_mem hz (L.rational_divide _)) hm
  have e := (N.domain h₂).nsmul_mem ok k
  rw [smul_add,L.divide_mul (NeZero.ne k)] at e
  have q := N.good_shift N.good_zero m
  rw [zero_add] at q
  have r := N.good_double h₂ q
  rw [twice_half] at r
  have s := (N.domain h₂).sub_mem e r
  rwa [add_sub_cancel_right] at s

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.good_of_fixed
