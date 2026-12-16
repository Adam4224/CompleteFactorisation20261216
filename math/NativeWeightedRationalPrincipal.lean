module

public import NativeWeightedRationalPoints
public import SmoothDenominatorMarginal

@[expose] public section

/-! Astra 6.2. The deterministic weighted principal term for the exact
ordinary and divided rational source intervals. -/
noncomputable section
namespace NativeWeightedRationalPrincipal

open Finset Real RationalProjection PhysicalRationalHistogram
open SmoothDenominatorMarginal NativeWeightedRationalPoints
open scoped Classical BigOperators
set_option maxHeartbeats 3800000
set_option maxRecDepth 13500

theorem fractionSum (Q q : ℕ) [NeZero Q] (V B : Finset ℕ) (w : ℕ→ℝ)
    (u : (ZMod Q)ˣ×(ZMod q)ˣ) : fraction Q q V B w u=∑b∈B,w b*PhysicalRationalHistogram.marginal Q q V {b} u := by
  simp only [fraction,PhysicalRationalHistogram.marginal,bucket,hist,sum_product,sum_singleton]
  rw [sum_comm]
  simp only [←mul_div_assoc,←sum_div]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  split <;> simp only [mul_one,mul_zero]

def coefficient (Q q : ℕ) [NeZero Q] (V : Finset ℕ) : ℝ :=
  ((V.card:ℝ)/q.totient)/(Fintype.card (ZMod Q)ˣ:ℝ)

def reference (Q q : ℕ) [NeZero Q] (V B : Finset ℕ) (w : ℕ→ℝ) : ℝ :=
  (∑b∈B,w b)*coefficient Q q V

theorem fromTransforms (Q q : ℕ) [NeZero Q] [NeZero q] (V B : Finset ℕ) (w : ℕ→ℝ)
    (u : (ZMod Q)ˣ×(ZMod q)ˣ) {E : ℝ} (E0 : 0≤E)
    (fit : ∀χ : CharacterPhases.Character q,χ≠1 →
      ‖DenominatorOrthogonality.transform χ V (OriginalRational.unit q)‖≤E) :
    |fraction Q q V B w u-reference Q q V B w|≤
      (∑b∈B,|w b|) * E/(Fintype.card (ZMod Q)ˣ:ℝ) := by
  let G : ℝ := Fintype.card (ZMod Q)ˣ
  let c := coefficient Q q V
  let S := fun b : ℕ=>PhysicalRationalHistogram.marginal Q q V {b} u
  have G0 : 0≤G := Nat.cast_nonneg _
  have each (b : ℕ) : |S b-c|≤E/G := by
    have h := DenominatorOrthogonality.averaged V {b} (OriginalRational.unit q) (OriginalRational.unit q) u.2 E0 fit
    simp only [DenominatorOrthogonality.collisions,sum_singleton,if_true,sqrt_one,mul_one,
      card_singleton,Nat.cast_one] at h
    dsimp only [S,c,coefficient]
    rw [asMarginal,←sub_div,abs_div,abs_of_nonneg G0]
    exact div_le_div_of_nonneg_right h G0
  have eq : fraction Q q V B w u-reference Q q V B w=∑b∈B,w b*(S b-c) := by
    rw [fractionSum,reference,sum_mul,←sum_sub_distrib]
    exact sum_congr rfl (fun b _=>by simp only [mul_sub,S,c])
  rw [eq]
  calc
    _ ≤ ∑b∈B,|w b*(S b-c)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑b∈B,|w b| * (E/G) := sum_le_sum (fun b _=>by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (each b) (abs_nonneg _))
    _ = _ := by rw [←sum_mul,mul_div_assoc]

theorem fromGRH (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(Q q y l t : ℕ) [NeZero Q] [NeZero q] (B : Finset ℕ) (w : ℕ→ℝ)
      (u : (ZMod Q)ˣ×(ZMod q)ˣ), l≤t →
    let V:=numerators q y l t
    let E:=2*(C*(q:ℝ)^SmoothPrefixTransfer.loss)*(t:ℝ)^(1/2+SmoothPrefixTransfer.loss)
    |fraction Q q V B w u-reference Q q V B w|≤
      (∑b∈B,|w b|) * E/(Fintype.card (ZMod Q)ˣ:ℝ) := by
  obtain ⟨C,C0,prefixBound⟩ := ArithmeticStripSource.sharp grh
  refine ⟨C,C0,?_⟩
  intro Q q y l t instQ instq B w u lt V E
  apply fromTransforms Q q V B w u (by dsimp only [E];positivity)
  intro χ hc
  rw [numeratorTransform]
  have nonneg : 0≤1/2+SmoothPrefixTransfer.loss := by norm_num [SmoothPrefixTransfer.loss]
  exact SmoothPhaseBounds.intervalLimit χ y l t lt nonneg (by positivity) le_rfl
    (prefixBound y q (NeZero.pos q) χ hc)

end NativeWeightedRationalPrincipal
