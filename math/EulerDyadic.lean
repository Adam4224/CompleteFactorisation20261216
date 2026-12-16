module

public import EulerPrimeShells
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Astra 6.2. The large-prime Euler sum from actual twisted prime
prefixes. A dyadic interval with a shortened last block has the same bound. -/
noncomputable section
namespace EulerDyadic
open Finset Complex CharacterPhases SmoothEulerSeries EulerPrimeShells
open scoped BigOperators Classical

theorem geometricTail (f : ℕ→ℂ) {K δ : ℝ} (kz : 0≤K) (ep : 0<δ)
    (block : ∀a b : ℕ,2≤a → a≤b → b≤2*a → ‖∑p∈Ioc a b,f p‖≤K*(a:ℝ)^(-δ))
    {a b : ℕ} (a₂ : 2≤a) (ab : a≤b) :
    ‖∑p∈Ioc a b,f p‖≤K*(a:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)) := by
  let r := (2:ℝ)^(-δ)
  have rp : 0<r := Real.rpow_pos_of_pos (by norm_num) _
  have ro : r<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ep)
  have den := sub_pos.mpr ro
  have iterate (j : ℕ) : ∀ (a b : ℕ),2≤a → a≤b → b≤2^j*a →
      ‖∑p∈Ioc a b,f p‖≤K*(a:ℝ)^(-δ)/(1-r) := by
    induction j with
    | zero =>
      intro a b _ ab upper
      have eq : a=b := le_antisymm ab (by simpa using upper)
      subst b
      simp only [Ioc_self,sum_empty,norm_zero]
      exact div_nonneg (mul_nonneg kz (Real.rpow_nonneg (Nat.cast_nonneg _) _)) den.le
    | succ j ih =>
      intro a b a₂ ab upper
      by_cases first : b≤2*a
      · apply (block _ _ a₂ ab first).trans
        exact le_div_self (mul_nonneg kz (Real.rpow_nonneg (Nat.cast_nonneg _) _)) den (by linarith only [rp])
      · have mid : 2*a≤b := le_of_lt (lt_of_not_ge first)
        have left := block a (2*a) a₂ (by omega) le_rfl
        have right := ih (2*a) b (by omega) mid (by simpa [pow_succ,mul_assoc] using upper)
        rw [←sum_Ioc_consecutive f (show a≤2*a by omega) mid]
        apply ((norm_add_le _ _).trans (add_le_add left right)).trans_eq
        rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
        change K*(a:ℝ)^(-δ)+K*(r*(a:ℝ)^(-δ))/(1-r)=_
        field_simp [den.ne'] <;> ring
  apply iterate b a b a₂ ab
  have grow (k : ℕ) : k≤2^k := by
    induction k with
    | zero => decide
    | succ j ih => rw [pow_succ];have pos : 0<2^j := pow_pos (by decide) _;omega
  exact (grow b).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem blockBound {m : ℕ} (χ : Character m) {σ τ V : ℝ} (sz : 0≤σ) (tz : 0≤τ) (vz : 0≤V) (t : ℝ)
    (input : ∀j : ℕ,2≤j → ‖primePrefix χ t j‖≤V*(j:ℝ)^τ)
    {a b : ℕ} (a₂ : 2≤a) (ab : a≤b) (ba : b≤2*a) :
    ‖∑p∈Ioc a b,primeSeries χ σ t p‖≤((2*2^τ/Real.log 2)*V)*(a:ℝ)^(τ-σ) := by
  have ap : (0:ℝ)<a := by exact_mod_cast (by omega : 0<a)
  have two : (2:ℝ)≤a := by exact_mod_cast a₂
  have logTwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  have logA := Real.log_le_log (by norm_num : (0:ℝ)<2) two
  have bound := shell χ sz t a₂ ab (M := V*(2*(a:ℝ))^τ) (fun j hj =>
    (input j (a₂.trans (mem_Icc.mp hj).1)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast ((mem_Icc.mp hj).2.trans ba)) tz) vz))
  rw [scale,Real.mul_rpow (by norm_num) ap.le] at bound
  apply bound.trans
  calc
    _ ≤ 2*(V*(2^τ*(a:ℝ)^τ))*((a:ℝ)^(-σ)/Real.log 2) := by
      apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg ap.le _) logTwo logA) (by positivity)
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add ap];ring

theorem head {m : ℕ} (χ : Character m) {σ : ℝ} (sz : 0≤σ) (so : σ<1) (t : ℝ) {z : ℕ}
    (zp : 1≤z) : ‖∑p∈Ioc 1 z,primeSeries χ σ t p‖≤(z:ℝ)^(1-σ)/(1-σ) := by
  have realPart : (line σ t).re=σ := by simp [line,Complex.mul_re]
  have each (p : ℕ) (_ : p∈Ioc 1 z) : ‖primeSeries χ σ t p‖≤(p:ℝ)^(-σ) := by
    by_cases pp : p.Prime
    · rw [primeSeries,if_pos pp,normCoefficient χ _ pp.pos,realPart]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (χ.norm_le_one _)
    · simp only [primeSeries,if_neg pp,norm_zero];exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have compare : (∑p∈Ioc 1 z,(p:ℝ)^(-σ))=∑j∈Ico 1 z,((j+1:ℕ):ℝ)^(-σ) := by
    clear each
    induction z,zp using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [sum_Ico_succ_top hk,sum_Ioc_succ_top hk,ih]
  have anti : AntitoneOn (fun x : ℝ => x^(-σ)) (Set.Icc ((1:ℕ):ℝ) (z:ℝ)) := by
    intro u hu v _ uv
    exact Real.rpow_le_rpow_of_nonpos ((by norm_num : (0:ℝ)<((1:ℕ):ℝ)).trans_le hu.1) uv (neg_nonpos.mpr sz)
  have bound := (norm_sum_le _ _).trans (sum_le_sum each)
  rw [compare] at bound
  apply (bound.trans (anti.sum_le_integral_Ico zp)).trans
  rw [integral_rpow (Or.inl (by linarith only [so])),Nat.cast_one,Real.one_rpow,show -σ+1=1-σ by ring]
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr so).le

end EulerDyadic
#print axioms EulerDyadic.geometricTail
#print axioms EulerDyadic.blockBound
#print axioms EulerDyadic.head
