module

public import PatternFrequency
public import DeterminantExceptions

@[expose] public section

/-! Astra 6.2. End-point and factorial errors for the actual prime-power
pattern, uniform in the requested phase, the retained score and the
growing order of inclusion-exclusion. -/
namespace UniformPattern
open Finset PatternArithmetic PatternFrequency ProgressionSieve DeterminantExceptions SmoothEuler
open scoped BigOperators Classical

noncomputable def cap (τ L : ℝ) := (1+1/τ)^(tiltConstant L)

theorem eulerMono (z : ℕ) (r s : ℝ) (rs : r≤s) (sneg : s<0) : euler z r≤euler z s := by
  apply prod_le_prod₀ (fun p hp => (inv_pos.mpr (localPositive (Nat.prime_of_mem_primesBelow hp)
    (rs.trans_lt sneg))).le)
  intro p hp
  have prime := Nat.prime_of_mem_primesBelow hp
  apply inv_anti₀ (localPositive prime sneg)
  exact sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast prime.one_lt.le) rs) 1

theorem smallProduct (z : ℕ) (s : Finset ℕ) (sub : s⊆(z+1).primesBelow) :
    (density s)⁻¹ ≤ euler z (-1) := by
  let v := fun p : ℕ => (1-(p:ℝ)^(-1:ℝ))⁻¹
  have ppos (p) (hp : p∈(z+1).primesBelow) := localPositive (Nat.prime_of_mem_primesBelow hp) (by norm_num : (-1:ℝ)<0)
  have one (p) (hp : p∈(z+1).primesBelow) : 1≤v p :=
    (one_le_inv₀ (ppos p hp)).mpr (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have eq : (density s)⁻¹=∏ p∈s,v p := by simp only [density,v,Real.rpow_neg_one,one_div,prod_inv_distrib]
  change _ ≤ ∏ p∈(z+1).primesBelow, v p
  rw [eq,← prod_sdiff sub]
  apply le_mul_of_one_le_left (prod_nonneg fun p hp => zero_le_one.trans (one p (sub hp)))
  calc
    (1:ℝ) = ∏ _p∈((z+1).primesBelow \ s), (1:ℝ) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp => one p (mem_sdiff.mp hp).1)

theorem costs (z : ℕ) (s : Finset ℕ) (sub : s⊆(z+1).primesBelow)
    {τ L : ℝ} (tp : 0<τ) (ts : τ≤1/2) (sc : τ*Real.log (2*(z:ℝ))≤L) :
    (density s)⁻¹≤cap τ L ∧ (∑ p∈s,1/(p:ℝ))≤Real.log (cap τ L) ∧ s.card≤z := by
  have capb := (eulerMono z (-1) (-1+τ) (by linarith) (by linarith)).trans (tilted z tp ts sc)
  refine ⟨(smallProduct z s sub).trans capb,?_,?_⟩
  · have sum := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p:ℝ)^(-1:ℝ)) sub
      (fun p _ _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
    simp only [one_div,← Real.rpow_neg_one]
    exact sum.trans ((reciprocalLower z (show (-1:ℝ)<0 by norm_num)).trans
      (Real.log_le_log (eulerPos z (by norm_num)) capb))
  · have included : s⊆Ioc 0 z := fun p hp => mem_Ioc.mpr
      ⟨(Nat.prime_of_mem_primesBelow (sub hp)).pos,Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow (sub hp))⟩
    simpa [Nat.card_Ioc] using card_le_card included

noncomputable def error (z k m U len : ℕ) (τ L : ℝ) :=
  (2*(Real.log (cap τ L))^k/(k.factorial:ℝ) + (1+(z:ℝ))^(k+1)*((m:ℝ)*U/len))*cap τ L

set_option maxHeartbeats 700000 in
theorem full (x len m a z h s U k : ℕ) (mp : 0<m) (lp : 0<len)
    (sq : s∣modulus z h) (su : s≤U)
    {τ L : ℝ} (tp : 0<τ) (ts : τ≤1/2) (sc : τ*Real.log (2*(z:ℝ))≤L) :
    let Q := modulus z h
    let A := ((len:ℝ)/m)*phaseDensity m a Q s
    |((withContent x len m a Q s).card:ℝ)-A| ≤ A*error z k m U len τ L := by
  intro Q A
  let E := free m Q s
  have sub : E⊆(z+1).primesBelow := by
    intro p hp
    have mem := (mem_filter.mp hp).1
    have prime := Nat.prime_of_mem_primeFactors mem
    have dv := (Nat.dvd_of_mem_primeFactors mem).trans (Nat.div_dvd_of_dvd sq)
    exact Nat.mem_primesBelow.mpr ⟨Nat.mem_smoothNumbers'.mp (modulusSmooth z h) p prime dv,prime⟩
  obtain ⟨rec,mass,size⟩ := costs z E sub tp ts sc
  have dp := densityPositive E (fun _ hp => Nat.prime_of_mem_primesBelow (sub hp))
  have phasePos : 0≤phaseDensity m a Q s := by
    dsimp only [phaseDensity]
    split
    · exact mul_nonneg (by positivity) dp.le
    · exact le_rfl
  have Epos : 0≤∑ p∈E,1/(p:ℝ) := sum_nonneg (fun _ _ => by positivity)
  have m1 := pow_le_pow_left₀ Epos mass k
  have m2 := pow_le_pow_left₀ (by positivity : 0≤1+(E.card:ℝ))
    (show 1+(E.card:ℝ)≤1+(z:ℝ) from add_le_add_right (by exact_mod_cast size) _) (k+1)
  have se : (m:ℝ)*s/len≤(m:ℝ)*U/len := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast su) (Nat.cast_nonneg m)) (Nat.cast_nonneg len)
  have actual := fullPhase x len m a Q s k mp (modulusPos z h) sq lp
  apply actual.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) phasePos)
  change (2*errorSum E k + (1+(E.card:ℝ))^(k+1)*((m:ℝ)*s/len))/density E ≤ _
  rw [div_eq_mul_inv,error]
  have logp : 0≤Real.log (cap τ L) := Epos.trans mass
  have ub : 2*errorSum E k + (1+(E.card:ℝ))^(k+1)*((m:ℝ)*s/len) ≤
      2*(Real.log (cap τ L))^k/(k.factorial:ℝ)+(1+(z:ℝ))^(k+1)*((m:ℝ)*U/len) := by
    apply add_le_add
    · rw [errorSum,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left m1 (by norm_num)) (Nat.cast_nonneg _)
    · exact mul_le_mul m2 se (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (pow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) _)
  exact mul_le_mul ub rec (inv_pos.mpr dp).le (add_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg logp k)) (Nat.cast_nonneg _))
    (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))))

end UniformPattern
#print axioms UniformPattern.costs
#print axioms UniformPattern.full
