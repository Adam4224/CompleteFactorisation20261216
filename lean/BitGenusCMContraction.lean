module

public import BitGenusCMShrink

@[expose] public section

/-! The projective displacement strictly contracts until the point is an actual period. -/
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


namespace Similitude
variable {p : ℕ} (S : L.Similitude p)
def act : Q L →+ Q L where
  toFun z := ⟨S.A z.val,linear_rat _ S.period z.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem act_period (i : M) : S.act (L.period i) = L.period (S.onPeriod i) :=
  Subtype.ext (S.onPeriod_eq i)

theorem act_zero (e : L.proj z.val = 0) : L.proj (S.act z).val = 0 := by
  rw [L.proj_zero] at e
  obtain ⟨i,hi⟩ := e
  exact (L.proj_zero _).mpr ⟨S.onPeriod i,by
    change _ = S.A z.val
    rw [← hi,S.onPeriod_eq]⟩

namespace Lift
variable {S} [CharP (κ O) p] (l : Lift N S)
include l

theorem shrink (h : Vicinity N P z μ) (pos : 0 < μ) (small : μ < 1) :
    O.valuation (P (S.act z).val) = 1 ∧ N.radius P (S.act z) < μ := by
  obtain ⟨t,ht⟩ := h.frame.control16 (P z.val ^ (8*p)) (S.act z) (h.level.pow 8)
  have v := ht.trans_lt (l.shrink_wave h pos small t)
  rw [h.origin,one_pow,mul_one] at v
  constructor
  · have a := h.level.bound _ (S.act z).property
    refine le_antisymm a (not_lt.mp fun d => ?_)
    have q := O.valuation.map_sub_lt (v.trans small) (by
      rw [map_pow]; exact pow_lt_one₀ zero_le d (by decide : (8:ℕ) ≠ 0) :
        O.valuation (P (S.act z).val ^ 8) < 1)
    rw [sub_right_comm,sub_self,zero_sub,Valuation.map_neg,map_pow,h.unit,one_pow] at q
    exact lt_irrefl _ q
  · obtain ⟨i,e⟩ := N.realize P (S.act z)
    have d := (N.wave_level h.frame.two (by decide : Even 4) i).bound _ L.rational.zero_mem
    have r := O.valuation.map_sub_lt (l.shrink_wave h pos small i) (strict_times d v)
    rw [e,error16]
    change O.valuation (N.wave 4 i (S.A z.val) - P (S.act z).val ^ 8 * N.wave 4 i 0) < μ
    convert r using 2
    ring

theorem iterate (lev : L.Level O 2 P) (u : P 0 = 1)
    (b : O.valuation (P z.val) = 1) (s : N.radius P z < 1) (k : ℕ) :
    L.proj (S.act^[k] z).val = 0 ∨ N.radius P (S.act^[k] z) ≤ N.radius P z := by
  induction k generalizing z with
  | zero => exact Or.inr le_rfl
  | succ k ih =>
    have h := l.frame.nearby lev u b
    rcases eq_or_lt_of_le (zero_le : (0:O.ValueGroup) ≤ N.radius P z) with e|e
    · rw [← e] at h
      have v := h.zero_radius
      left
      clear ih
      generalize k+1 = n
      induction n with
      | zero => exact v
      | succ n hn => rw [Function.iterate_succ_apply']; exact S.act_zero hn
    · obtain ⟨a,d⟩ := l.shrink h e s
      rw [Function.iterate_succ_apply]
      exact (ih a (d.trans s)).imp_right fun f => f.trans d.le
theorem periodic_near (lev : L.Level O 2 P) (u : P 0 = 1) (b : O.valuation (P z.val) = 1)
    (s : N.radius P z < 1) {n : ℕ} (hn : 0 < n)
    (e : L.proj (S.act^[n] z).val = L.proj z.val) : L.proj z.val = 0 := by
  have h := l.frame.nearby lev u b
  rcases eq_or_lt_of_le (zero_le : (0:O.ValueGroup) ≤ N.radius P z) with q|q
  · rw [← q] at h
    exact h.zero_radius
  obtain ⟨a,d⟩ := l.shrink h q s
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have c := l.frame.congruent lev e
  rw [Function.iterate_succ_apply] at c e
  exact (l.iterate lev u a (d.trans s) k).elim (fun f => e.symm.trans f) fun f =>
    False.elim (d.not_ge (c.ge.trans f))
theorem periodic (hz : l.frame.uniformize z = 0) {n : ℕ} (hn : 0 < n)
    (e : L.proj (S.act^[n] z).val = L.proj z.val) : L.proj z.val = 0 := by
  obtain ⟨P,lev,u,_⟩ := N.pair_unit l.frame.two
  obtain ⟨b,s⟩ := l.frame.start lev u hz
  exact l.periodic_near lev u b s hn e
end Lift
end Similitude

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.Lift.periodic
