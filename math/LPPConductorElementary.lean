module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. A direct telescoping prime-product bound sufficient for
the loss from every actual conductor, including small index. -/
noncomputable section
namespace LPPConductorElementary
open Finset Real
open scoped BigOperators

def unitFactor (p : ℕ) : ℝ := 1-1/p

theorem byCard (s : Finset ℕ) (lower : ∀p∈s,2≤p) :
    (1:ℝ)/((s.card:ℝ)+1)≤∏p∈s,unitFactor p := by
  classical
  induction' s using Finset.strongInduction with s ih
  by_cases has : s.Nonempty
  · let m := s.max' has
    have hm : m∈s := s.max'_mem has
    have s0 : 0<s.card := card_pos.mpr has
    have cardMax : s.card+1≤m := by
      have h := card_le_card (show s⊆Icc (2:ℕ) m from fun p hp=>
        mem_Icc.mpr ⟨lower p hp,s.le_max' p hp⟩)
      rw [Nat.card_Icc] at h
      omega
    have mBound : ((s.card:ℝ)+1)≤(m:ℝ) := by exact_mod_cast cardMax
    have t := ih (s.erase m) (erase_ssubset hm) (fun p hp=>lower p (mem_erase.mp hp).2)
    have cardEq : (s.erase m).card+1=s.card := by rw [card_erase_of_mem hm]; omega
    have cardEqReal : (((s.erase m).card:ℕ):ℝ)+1=s.card := by exact_mod_cast cardEq
    rw [cardEqReal] at t
    have k0 : (0:ℝ)<s.card := Nat.cast_pos.mpr s0
    have plus : (0:ℝ)<(s.card:ℝ)+1 := by positivity
    have step : (s.card:ℝ)/((s.card:ℝ)+1)≤unitFactor m := by
      calc
        _ = 1-1/((s.card:ℝ)+1) := by field_simp [plus.ne'] <;> ring
        _ ≤ _ := sub_le_sub_left (one_div_le_one_div_of_le plus mBound) _
    rw [←prod_erase_mul s unitFactor hm]
    calc
      _ = (1/(s.card:ℝ))*((s.card:ℝ)/((s.card:ℝ)+1)) := by
        field_simp [k0.ne',plus.ne']
      _ ≤ _ := mul_le_mul t step (by positivity) ((by positivity : 0≤1/(s.card:ℝ)).trans t)
  · simp [not_nonempty_iff_eq_empty.mp has]

theorem logTwo : (1/2:ℝ)≤log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by positivity)
  rw [log_inv] at h
  norm_num at h ⊢
  linarith only [h]

theorem byProduct {s : Finset ℕ} {n : ℕ} (lower : ∀p∈s,2≤p)
    (product : (∏p∈s,p)≤n) : (1:ℝ)/(1+2*log n)≤∏p∈s,unitFactor p := by
  have pw : 2^s.card≤(∏p∈s,p) := by
    rw [←prod_const]
    exact prod_le_prod' lower
  have asReal : (2:ℝ)^s.card≤(n:ℝ) := by exact_mod_cast pw.trans product
  have L := log_le_log (by positivity) asReal
  rw [log_pow] at L
  have c := mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg s.card : (0:ℝ)≤s.card)
  have kLE : (s.card:ℝ)≤2*log n := by linarith only [L,c]
  exact (one_div_le_one_div_of_le (by positivity)
    (by linarith only [kLE] : (s.card:ℝ)+1≤1+2*log n)).trans (byCard s lower)

theorem actualPrimeProduct {n : ℕ} (positive : 0<n) :
    (1:ℝ)/(1+2*log n)≤∏p∈n.primeFactors,unitFactor p :=
  byProduct (fun _ hp=>(Nat.prime_of_mem_primeFactors hp).two_le)
    (Nat.le_of_dvd positive (Nat.prod_primeFactors_dvd n))

theorem conductorCorrection {n : ℕ} (positive : 0<n) :
    ((1:ℝ)/(1+2*log n))^6≤∏p∈n.primeFactors,(unitFactor p)^6 := by
  rw [Finset.prod_pow]
  exact pow_le_pow_left₀ (by positivity : 0≤(1:ℝ)/(1+2*log n)) (actualPrimeProduct positive) 6

end LPPConductorElementary
#print axioms LPPConductorElementary.actualPrimeProduct
#print axioms LPPConductorElementary.conductorCorrection
