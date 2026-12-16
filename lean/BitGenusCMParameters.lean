module

public import BitGenusCMAmplification

@[expose] public section

/-! Move a centered test to any rational point, cancelling the translation factors by a complementary shift. -/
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


theorem paired (h : L.Level O n F) (g : L.Level O n G) (hx : x ∈ L.rational) :
    L.Level O (n+n) (fun z => shift n (-x) F z * shift n x G z) := by
  refine ⟨(h.hol.shifted _).mul (g.hol.shifted _),fun b z => ?_,fun z hz =>
    val_mul (h.bound.shifted (L.rational.neg_mem hx) n z hz) (g.bound.shifted hx n z hz)⟩
  rw [h.law.shifted,g.law.shifted,phase_neg',inv_pow,pow_add]
  have a := inv_mul_cancel₀ (pow_ne_zero (2*n) (phase_ne (L.ι b) x))
  linear_combination (phase (L.ι b) z ^ n) ^ 2 * shift n (-x) F z * shift n x G z * a

theorem centered (T : N.Frame) (i : Probe) :
    ∃ F, L.Level O 16 F ∧ F 0 = 0 ∧ ∀ v, D 16 F v 0 = T.probe i v := by
  obtain ⟨P,g,u,d⟩ := N.pair_unit T.two
  have h : L.Level O 16 (N.wave 4 i) := N.wave_level T.two (by decide : Even 4) i
  have a : L.Level O 16 (fun z => P z ^ 8) := g.pow 8
  refine ⟨_,h.minus (a.scale (h.bound _ L.rational.zero_mem)),?_,fun v => ?_⟩
  · rw [u,one_pow,mul_one,sub_self]
  rw [D_minus h.hol (a.scale (h.bound _ L.rational.zero_mem)).hol,
    a.hol.D_const]
  have b : D 16 (fun z => P z ^ 8) v 0 = 0 := by
    exact (g.hol.D_pow 8 v 0).trans (by rw [d,mul_zero])
  rw [b,mul_zero,sub_zero]
  rfl

theorem local_test (T : N.Frame) (hx : x ∈ L.rational) (i : Probe) :
    ∃ F, L.Level O 32 F ∧ F x = 0 ∧ ∀ v, O.valuation (D 32 F v x) = O.valuation (T.probe i v) := by
  obtain ⟨F,h,z,d⟩ := centered T i
  obtain ⟨P,g,u⟩ := N.pair_at T.two T.good (L.rational.add_mem hx hx)
  have a : L.Level O 16 (fun t => P t ^ 8) := g.pow 8
  refine ⟨_,paired h a hx,?_,fun v => ?_⟩
  · rw [shift,add_neg_cancel,z,mul_zero,zero_mul]
  change O.valuation (D (16+16) _ v x) = _
  rw [(h.hol.shifted _).D_mul (a.hol.shifted _),h.hol.D_translate,shift,shift,add_neg_cancel,z,
    mul_zero,zero_mul,add_zero,d]
  have hn := L.rational.neg_mem hx
  rw [map_mul,map_mul,map_pow,val_phase O hn hn,one_pow,one_mul,map_mul,map_pow,
    val_phase O hx hn,one_pow,one_mul,map_pow,u,one_pow,mul_one]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.local_test
