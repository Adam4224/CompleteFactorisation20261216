module

public import SmoothSieveTransfer

@[expose] public section

/-! Astra 6.2. Uniform product losses in the ordinary smooth-pattern
numerator. Only primes of the unit modulus can exceed the pattern cutoff. -/
namespace SaddleProducts
open Finset SmoothEuler UniformPattern SmoothPatternCounts SmoothSieveTransfer SmoothIntervals
open scoped BigOperators

noncomputable def reciprocal (s : Finset ℕ) (r : ℝ) := ∏ p∈s,(1-(p:ℝ)^r)⁻¹
noncomputable def global (h z : ℕ) (γ L : ℝ) :=
  cap γ L * Real.exp ((h.size:ℝ)*(z:ℝ)^(-1+γ)/(1-(2:ℝ)^(-(1/2:ℝ))))

theorem reciprocalSubset (s t : Finset ℕ) (sub : s⊆t) (primes : ∀p∈t,p.Prime) {r : ℝ} (neg : r<0) :
    reciprocal s r≤reciprocal t r := by
  let v := fun p : ℕ => (1-(p:ℝ)^r)⁻¹
  have one (p) (hp : p∈t) : 1≤v p := (one_le_inv₀ (localPositive (primes p hp) neg)).mpr
    (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  unfold reciprocal
  rw [← prod_sdiff sub]
  apply le_mul_of_one_le_left (prod_nonneg fun p hp => zero_le_one.trans (one p (sub hp)))
  calc
    (1:ℝ) = ∏ _p∈(t \ s),(1:ℝ) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp => one p (mem_sdiff.mp hp).1)

theorem reciprocalMonotone (s : Finset ℕ) (primes : ∀p∈s,p.Prime) {r θ : ℝ} (rs : r≤θ) (neg : θ<0) :
    reciprocal s r ≤ reciprocal s θ := by
  apply prod_le_prod₀ (fun p hp => (inv_pos.mpr (localPositive (primes p hp) (rs.trans_lt neg))).le)
  intro p hp
  apply inv_anti₀ (localPositive (primes p hp) neg)
  exact sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (primes p hp).one_lt.le) rs) 1

theorem positiveToReciprocal (s : Finset ℕ) (primes : ∀p∈s,p.Prime) {r : ℝ} (neg : r<0) :
    positive s r≤reciprocal s r := by
  apply prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  intro p hp
  rw [← one_div,le_div_iff₀ (localPositive (primes p hp) neg)]
  nlinarith only [sq_nonneg ((p:ℝ)^r)]

theorem tailFactor {z p : ℕ} (zp : 0<z) (pp : p.Prime) (above : z≤p)
    {r : ℝ} (tiny : r≤-(1/2:ℝ)) :
    (1-(p:ℝ)^r)⁻¹ ≤ Real.exp ((z:ℝ)^r/(1-(2:ℝ)^(-(1/2:ℝ)))) := by
  let a := (p:ℝ)^r
  let b := (2:ℝ)^(-(1/2:ℝ))
  have ap : 0<1-a := localPositive pp (by linarith : r<0)
  have bp : 0<1-b := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have ab : a≤b := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pp.one_lt.le) tiny).trans
    (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast pp.two_le) (by norm_num))
  have az : a≤(z:ℝ)^r := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast zp)
    (by exact_mod_cast above) (by linarith)
  have lg := Real.log_le_sub_one_of_pos (inv_pos.mpr ap)
  rw [show (1-a)⁻¹-1=a/(1-a) by field_simp <;> ring] at lg
  apply (Real.log_le_iff_le_exp (inv_pos.mpr ap)).mp
  exact lg.trans ((div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) bp (by linarith)).trans
    (div_le_div_of_nonneg_right az bp.le))

theorem allFactors (y h Q s z : ℕ) (hp : 0<h) (zp : 0<z) (sq : s∣Q) (smoothQ : smooth z Q)
    {γ L : ℝ} (gp : 0<γ) (gs : γ≤1/2) (sc : γ*Real.log (2*(z:ℝ))≤L) :
    reciprocal (forbidden y h Q s) (-1+γ) ≤ global h z γ L := by
  classical
  let E := forbidden y h Q s
  let small := E.filter (·≤z)
  let large := E.filter (fun p => ¬p≤z)
  let r := -1+γ
  let B := (z:ℝ)^r/(1-(2:ℝ)^(-(1/2:ℝ)))
  have rn : r<0 := by dsimp [r]; linarith
  have prime (p) (pe : p∈E) : p.Prime := by
    rcases mem_union.mp pe with a|b
    · exact Nat.prime_of_mem_primeFactors (mem_filter.mp a).1
    · exact Nat.prime_of_mem_primeFactors b
  have sub : small⊆(z+1).primesBelow := fun p ph => Nat.mem_primesBelow.mpr
    ⟨Nat.lt_succ_of_le (mem_filter.mp ph).2,prime p (mem_filter.mp ph).1⟩
  have big : large⊆h.primeFactors := by
    intro p ph
    obtain ⟨pe,pz⟩ := mem_filter.mp ph
    rcases mem_union.mp pe with a|b
    · exact (mem_filter.mp a).1
    · have ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp b
      exact (pz (Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp smoothQ p pr (dv.trans (Nat.div_dvd_of_dvd sq))))).elim
  have sm : reciprocal small r ≤ cap γ L :=
    (reciprocalSubset _ _ sub (fun _ ph => Nat.prime_of_mem_primesBelow ph) rn).trans (tilted z gp gs sc)
  have bz : 0≤B := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sub_nonneg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (by norm_num : -(1/2:ℝ)<0)).le)
  have hi : reciprocal large r ≤ Real.exp ((h.size:ℝ)*B) := by
    calc
      _ ≤ ∏ _p∈large,Real.exp B := by
        apply prod_le_prod₀ (fun p ph => (inv_pos.mpr (localPositive (prime p (mem_filter.mp ph).1) rn)).le)
        intro p ph
        exact tailFactor zp (prime p (mem_filter.mp ph).1) (Nat.lt_of_not_ge (mem_filter.mp ph).2).le
          (by dsimp [r];linarith)
      _ = Real.exp ((large.card:ℝ)*B) := by rw [← Real.exp_sum,sum_const,nsmul_eq_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by
        exact_mod_cast (card_le_card big).trans (TotientLoss.primeCount h hp).le) bz)
  have split : reciprocal E r=reciprocal small r*reciprocal large r :=
    (prod_filter_mul_prod_filter_not E (·≤z) (fun p : ℕ => (1-(p:ℝ)^r)⁻¹)).symm
  rw [show reciprocal (forbidden y h Q s) (-1+γ)=reciprocal E r from rfl,split]
  have top := mul_le_mul sm hi (prod_nonneg fun p ph => (inv_pos.mpr (localPositive (prime p (mem_filter.mp ph).1) rn)).le)
    (show 0≤cap γ L by dsimp [cap];positivity)
  convert top using 1
  dsimp only [global,B,r]
  rw [mul_div_assoc]

end SaddleProducts
#print axioms SaddleProducts.positiveToReciprocal
#print axioms SaddleProducts.allFactors
