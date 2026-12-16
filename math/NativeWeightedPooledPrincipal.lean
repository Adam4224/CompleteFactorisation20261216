module

public import NativeWeightedRationalPrincipal
public import FifthIncoming

@[expose] public section

/-! Astra 6.2. Denominator weighting commutes with the actual disjoint
rational source-octave decomposition. Each tag pays its own divided
interval allowance at the appropriate residue. -/
noncomputable section
namespace NativeWeightedPooledPrincipal

open Finset Real FifthIncoming
open NativeWeightedRationalPoints NativeWeightedRationalPrincipal
open scoped Classical BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

theorem fractionPooled {Q q y M V P : ℕ} [NeZero Q] [Fact q.Prime]
    (yp : y≤P) (qp : q≤P) (B : Finset ℕ) (w : ℕ→ℝ) (u : (ZMod Q)ˣ×(ZMod q)ˣ) :
    fraction Q q (pooledNumerators q y M V P) B w u=
      ∑p∈sourcePrimes P,fraction Q q (tagNumerators q y M V p) B w (u.1,u.2/OriginalRational.unit q p) := by
  simp only [fractionSum,pooledMarginal yp qp,mul_sum]
  exact sum_comm

theorem referencePooled {Q q y M V P : ℕ} [NeZero Q] (yp : y≤P) (B : Finset ℕ) (w : ℕ→ℝ) :
    reference Q q (pooledNumerators q y M V P) B w=
      ∑p∈sourcePrimes P,reference Q q (tagNumerators q y M V p) B w := by
  simp only [reference,coefficient,pooledCard yp,Nat.cast_sum,sum_div,mul_sum]

def allowance (C : ℝ) (q M V P : ℕ) : ℝ :=
  ∑p∈sourcePrimes P,2*(C*(q:ℝ)^SmoothPrefixTransfer.loss)*
    (((M*V)/(8*p):ℕ):ℝ)^(1/2+SmoothPrefixTransfer.loss)

theorem fromGRH (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(Q q y M V P : ℕ) [NeZero Q] [Fact q.Prime], y≤P → q≤P →
      ∀(B : Finset ℕ) (w : ℕ→ℝ) (u : (ZMod Q)ˣ×(ZMod q)ˣ),
    |fraction Q q (pooledNumerators q y M V P) B w u-reference Q q (pooledNumerators q y M V P) B w|≤
      (∑b∈B,|w b|) * allowance C q M V P/(Fintype.card (ZMod Q)ˣ:ℝ) := by
  obtain ⟨C,C0,uniform⟩ := NativeWeightedRationalPrincipal.fromGRH grh
  refine ⟨C,C0,?_⟩
  intro Q q y M V P instQ pr yp qp B w u
  have tag (p : ℕ) (hp : p∈sourcePrimes P) :
      |fraction Q q (tagNumerators q y M V p) B w (u.1,u.2/OriginalRational.unit q p)-
        reference Q q (tagNumerators q y M V p) B w|≤
      (∑b∈B,|w b|) * (2*(C*(q:ℝ)^SmoothPrefixTransfer.loss)*
        (((M*V)/(8*p):ℕ):ℝ)^(1/2+SmoothPrefixTransfer.loss))/(Fintype.card (ZMod Q)ˣ:ℝ) := by
    have pp := (sourcePrimeData hp).1.pos
    have lo : (M*V-1)/(16*p)≤(M*V)/(8*p) :=
      (Nat.div_le_div_right (Nat.sub_le _ _)).trans
        (Nat.div_le_div_left (by omega) (Nat.mul_pos (by decide) pp))
    exact uniform Q q y ((M*V-1)/(16*p)) ((M*V)/(8*p)) B w (u.1,u.2/OriginalRational.unit q p) lo
  rw [fractionPooled yp qp,referencePooled yp,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have h := sum_le_sum tag
  rw [←sum_div,←mul_sum] at h
  exact h

end NativeWeightedPooledPrincipal
