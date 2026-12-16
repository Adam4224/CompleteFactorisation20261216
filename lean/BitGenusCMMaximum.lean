module

public import BitGenusCMDivision

@[expose] public section

/-! Normalization at a half-period of maximum valuation. -/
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

def lift (L : Periods M) (x : L.Torus) : V := (L.proj_onto x).choose

@[simp] theorem proj_lift (L : Periods M) (x : L.Torus) : L.proj (L.lift x) = x :=
  (L.proj_onto x).choose_spec

theorem val_congr (f : L.Section ε) (O : ValuationSubring ℂ) {z w : V}
    (hz : z ∈ L.rational) (h : L.proj z = L.proj w) :
    O.valuation (f.unitary z) = O.valuation (f.unitary w) := by
  rw [eq_comm,← sub_eq_zero,← map_sub,L.proj_zero] at h
  obtain ⟨m,hm⟩ := h
  rw [show w = z+L.ι m by rw [hm]; abel,val_period f O hz]

theorem max_at (f : L.Section ε) (O : ValuationSubring ℂ) {n : ℕ} (hn : 0 < n) :
    ∃ z : V, n • L.proj z = 0 ∧ ∀ w : V, n • L.proj w = 0 →
      O.valuation (f.unitary w) ≤ O.valuation (f.unitary z) := by
  let d := L.division_finite hn
  obtain ⟨x,hx,h⟩ := d.toFinset.exists_max_image
    (fun x => O.valuation (f.unitary (L.lift x))) ⟨0,d.mem_toFinset.mpr (smul_zero n)⟩
  refine ⟨L.lift x,by rw [proj_lift]; exact d.mem_toFinset.mp hx,fun w hw => ?_⟩
  rw [val_congr f O ((L.rational_iff _).mpr ⟨n,hn,hw⟩) (L.proj_lift (L.proj w)).symm]
  exact h _ (d.mem_toFinset.mpr hw)

def scale (f : L.Section ε) (c : ℂ) : L.Section ε where
  val z := f.val z / c
  continuous := f.continuous.div_const _
  lines g dg := (f.lines g dg).div_const _
  automorphic m z := by rw [f.automorphic,mul_div_assoc]

theorem scale_unitary (f : L.Section ε) (c : ℂ) (z : V) :
    (scale f c).unitary z = f.unitary z / c := by
  unfold Section.unitary scale
  dsimp
  ring

structure Normalized (L : Periods M) (O : ValuationSubring ℂ) where
  char : Characteristic
  f : L.Section char
  nonzero : f.val 0 ≠ 0
  symmetric : ∀ z, f.unitary (-z) = f.unitary z
  unit : ∃ z, (2:ℕ) • L.proj z = 0 ∧ f.unitary z = 1
  bound : ∀ z, (2:ℕ) • L.proj z = 0 → O.valuation (f.unitary z) ≤ 1

theorem normalized (L : Periods M) (O : ValuationSubring ℂ) : Nonempty (L.Normalized O) := by
  obtain ⟨ε,hε⟩ := L.some_nonzero
  let f := L.canonical ε
  obtain ⟨x,hx,h⟩ := max_at f O (show 0 < 2 by decide)
  have nz : f.unitary x ≠ 0 := by
    intro e
    have a := h 0 (by simp)
    rw [e,map_zero,nonpos_iff_eq_zero,Valuation.zero_iff] at a
    exact hε (by simpa [Section.unitary,f,canonical] using a)
  refine ⟨ε,scale f (f.unitary x),div_ne_zero hε nz,?_,⟨x,hx,?_⟩,?_⟩
  · intro z
    rw [scale_unitary,scale_unitary]
    simp only [Section.unitary,f,canonical,L.symmetric,weight,inner_neg_left,inner_neg_right,neg_neg]
  · rw [scale_unitary,div_self nz]
  · intro z hz
    rw [scale_unitary,map_div₀]
    exact div_le_one_of_le₀ (h z hz) zero_le

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.normalized
