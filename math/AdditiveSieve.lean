module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The one-sided interval large sieve for the additive
frequencies in the rational environment. -/
open Finset MeasureTheory Complex
open scoped Real RealInnerProductSpace ComplexConjugate BigOperators
namespace AdditiveSieve

noncomputable def freq (n : ℤ) : ℂ := (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
noncomputable def wave (n : ℤ) (x : ℝ) : ℂ := Complex.exp (freq n * (x:ℂ))
noncomputable def poly (s : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ s, a n * wave n x

theorem waveContinuous (n : ℤ) : Continuous (wave n) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

theorem polyContinuous (s : Finset ℕ) (a : ℕ → ℂ) : Continuous (poly s a) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (waveContinuous n)

theorem waveDeriv (n : ℤ) (x : ℝ) : HasDerivAt (wave n) (freq n * wave n x) x := by
  have h := ((((hasDerivAt_id (x:ℂ)).const_mul (freq n)).cexp).comp_ofReal (z:=x))
  simpa [wave,mul_comm] using! h

theorem polyDeriv (s : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (poly s a) (poly s (fun n => a n * freq n) x) x := by
  simpa [poly,mul_assoc] using!
    HasDerivAt.fun_sum (u:=s) (fun n _ => (waveDeriv n x).const_mul (a n))

theorem wavePair (i j : ℕ) (x : ℝ) :
    wave i x * conj (wave j x) = wave ((i:ℤ)-j) x := by
  simp only [wave,freq,← Complex.exp_conj,← Complex.exp_add, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Int.cast_sub, Int.cast_natCast, map_natCast]
  congr 1; ring

theorem waveIntegral (i j : ℕ) :
    (∫ x:ℝ in (0:ℝ)..1, wave ((i:ℤ)-j) x) = if i=j then (1:ℂ) else 0 := by
  by_cases h : i=j
  · subst j; simp [wave,freq]
  · have nz : ((i:ℤ)-j)≠0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have c0 : freq ((i:ℤ)-j) ≠ 0 := by
      unfold freq
      exact mul_ne_zero (Int.cast_ne_zero.mpr nz)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
    simp only [wave, if_neg h]
    rw [integral_exp_mul_complex c0]
    have e1 : Complex.exp (freq ((i:ℤ)-j))=1 := Complex.exp_int_mul_two_pi_mul_I _
    simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,e1,sub_self,zero_div]

theorem parseval (s : Finset ℕ) (a : ℕ → ℂ) :
    (∫ x:ℝ in (0:ℝ)..1, ‖poly s a x‖^2) = ∑ n ∈ s, ‖a n‖^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  let term (i j : ℕ) (x : ℝ) := (a i * conj (a j)) * wave ((i:ℤ)-j) x
  have expansion (x : ℝ) : ((‖poly s a x‖^2 : ℝ):ℂ) = ∑ i ∈ s, ∑ j ∈ s, term i j x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [poly,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    dsimp only [term]
    rw [← wavePair]
    ring
  have ct (i j : ℕ) : Continuous (term i j) := continuous_const.mul (waveContinuous _)
  simp_rw [expansion]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => ct i j)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => (ct _ j).intervalIntegrable _ _)]
  simp_rw [term,intervalIntegral.integral_const_mul,waveIntegral]
  push_cast
  apply sum_congr rfl; intro i hi
  simp [mul_ite,hi,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Average to the right of a point, paying the integral of the absolute
derivative on that one interval. Endpoints may be real. -/
theorem rightSample (f d : ℝ → ℝ) (cf : Continuous f) (cd : Continuous d)
    (der : ∀ t, HasDerivAt f (d t) t) (x δ : ℝ) (hδ : 0 < δ) :
    δ*f x ≤ (∫ u in x..x+δ, f u) + δ*(∫ u in x..x+δ, |d u|) := by
  let V := ∫ u in x..x+δ, |d u|
  have pt (t : ℝ) (ht : t ∈ Set.Icc x (x+δ)) : f x ≤ f t + V := by
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=t)
      (fun u _ => der u) (cd.intervalIntegrable _ _)
    have ha := intervalIntegral.abs_integral_le_integral_abs (f:=d) ht.1 (μ:=volume)
    rw [ft] at ha
    have mono := intervalIntegral.integral_mono_interval (f:=fun u => |d u|) le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun u => abs_nonneg (d u))
      (cd.abs.intervalIntegrable (μ:=volume) x (x+δ))
    change _ ≤ V at mono
    linarith [(abs_le.mp ha).1]
  have ha := intervalIntegral.integral_mono_on (by linarith : x≤x+δ)
    (continuous_const.intervalIntegrable (μ:=volume) x (x+δ))
    ((cf.add continuous_const).intervalIntegrable (μ:=volume) x (x+δ)) pt
  change _ ≤ ∫ u in x..x+δ, f u + V at ha
  rw [intervalIntegral.integral_const,intervalIntegral.integral_add
    (cf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul,smul_eq_mul] at ha
  exact ha


theorem disjointIntegrals {ι : Type*} (s : Finset ι) (z : ι → ℝ) {δ : ℝ} (hd : 0≤δ)
    (start : ∀ i ∈ s, 0 ≤ z i) (stop : ∀ i ∈ s, z i+δ ≤ 1)
    (separated : ∀ i ∈ s, ∀ j ∈ s, i≠j → δ≤|z i-z j|)
    (f : ℝ → ℝ) (cf : Continuous f) (pos : ∀ x, 0≤f x) :
    (∑ i ∈ s, ∫ u in z i..z i+δ, f u) ≤ ∫ u in (0:ℝ)..1, f u := by
  classical
  let arc (i : ι) := Set.Ioc (z i) (z i+δ)
  have pairwise : (s : Set ι).PairwiseDisjoint arc := by
    intro i hi j hj diff
    apply Set.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨l,r⟩ := ht
    obtain ⟨l',r'⟩ := ht'
    have sep := separated i hi j hj diff
    rcases le_total (z i) (z j) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at sep; linarith
    · rw [_root_.abs_of_nonneg (sub_nonneg.mpr h)] at sep; linarith
  have subset : (⋃ i ∈ s, arc i) ⊆ Set.Ioc (0:ℝ) 1 :=
    Set.iUnion₂_subset fun i hi x hx => ⟨(start i hi).trans_lt hx.1,hx.2.trans (stop i hi)⟩
  have toSet (i : ι) : (∫ u in z i..z i+δ, f u) = ∫ u in arc i, f u :=
    intervalIntegral.integral_of_le (by linarith)
  simp_rw [toSet]
  rw [← integral_biUnion_finset s (s:=arc) (fun _ _ => measurableSet_Ioc) pairwise
    (fun _ _ => cf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  exact setIntegral_mono_set (cf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall pos) (Filter.Eventually.of_forall subset)

theorem freqNorm (n : ℕ) : ‖freq (n:ℤ)‖ = (n:ℝ)*(2*Real.pi) := by
  simp [freq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]

theorem freqEnergy (s : Finset ℕ) (a : ℕ → ℂ) (T : ℕ) (bound : ∀ n ∈ s, n≤T) :
    (∑ n ∈ s, ‖a n * freq n‖^2) ≤
      (2*Real.pi*(T+1))^2 * ∑ n ∈ s, ‖a n‖^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have b : (n:ℝ) ≤ T+1 := by
    have le : (n:ℝ)≤T := by exact_mod_cast bound n hn
    linarith
  have order : (n:ℝ)*(2*Real.pi) ≤ 2*Real.pi*(T+1) := by
    rw [mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left b (by positivity)
  rw [norm_mul, mul_pow, freqNorm, mul_comm _ (‖a n‖^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) order 2) (sq_nonneg _)

theorem derivativeBudget (s : Finset ℕ) (a : ℕ → ℂ) (T : ℕ) (bound : ∀ n ∈ s, n≤T) :
    let F := poly s a
    let V := poly s (fun n => a n * freq n)
    (∫ u in (0:ℝ)..1, |2*inner ℝ (F u) (V u)|) ≤
      2*(2*Real.pi*(T+1))*∑ n ∈ s, ‖a n‖^2 := by
  intro F V
  let C : ℝ := 2*Real.pi*(T+1)
  have cp : 0<C := by dsimp only [C]; positivity
  have cF : Continuous F := polyContinuous _ _
  have cV : Continuous V := polyContinuous _ _
  have cf : Continuous (fun x => |2*inner ℝ (F x) (V x)|) := (continuous_const.mul (cF.inner cV)).abs
  have cg : Continuous (fun x => C*‖F x‖^2 + C⁻¹*‖V x‖^2) :=
    (continuous_const.mul (cF.norm.pow 2)).add (continuous_const.mul (cV.norm.pow 2))
  have pt (x : ℝ) : |2*inner ℝ (F x) (V x)| ≤ C*‖F x‖^2 + C⁻¹*‖V x‖^2 := by
    have inn : |inner ℝ (F x) (V x)| ≤ ‖F x‖*‖V x‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (F x) (V x)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (mul_le_mul_of_nonneg_left inn (by norm_num : (0:ℝ)≤2)).trans
    apply le_of_mul_le_mul_left _ cp
    have inv := mul_inv_cancel₀ cp.ne'
    calc
      C*(2*(‖F x‖*‖V x‖)) ≤ C^2*‖F x‖^2 + ‖V x‖^2 := by nlinarith [sq_nonneg (C*‖F x‖-‖V x‖)]
      _ = C*(C*‖F x‖^2+C⁻¹*‖V x‖^2) := by rw [mul_add,← mul_assoc C C⁻¹,inv]; ring
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable (μ:=volume) _ _) (fun x _ => pt x)
  have hF : IntervalIntegrable (fun u => C * ‖F u‖^2) volume 0 1 :=
    (continuous_const.mul (cF.norm.pow 2)).intervalIntegrable _ _
  have hV : IntervalIntegrable (fun u => C⁻¹ * ‖V u‖^2) volume 0 1 :=
    (continuous_const.mul (cV.norm.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hF hV, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  rw [show (∫ u in (0:ℝ)..1, ‖F u‖^2) = _ from parseval s a,
    show (∫ u in (0:ℝ)..1, ‖V u‖^2) = _ from parseval s (fun n => a n * freq n)] at h
  have e := mul_le_mul_of_nonneg_left (freqEnergy s a T bound) (inv_nonneg.mpr cp.le)
  change C⁻¹*_ ≤ C⁻¹*(C^2*_) at e
  have simpC (v : ℝ) : C⁻¹*(C^2*v)=C*v := by field_simp [cp.ne'] <;> ring
  rw [simpC] at e
  change _ ≤ 2*C*_
  linarith

theorem largeSieve {ι : Type*} (points : Finset ι) (z : ι → ℝ) {δ : ℝ} (hd : 0<δ)
    (start : ∀ i ∈ points, 0 ≤ z i) (stop : ∀ i ∈ points, z i+δ ≤ 1)
    (separated : ∀ i ∈ points, ∀ j ∈ points, i≠j → δ≤|z i-z j|)
    (s : Finset ℕ) (a : ℕ → ℂ) (T : ℕ) (bound : ∀ n ∈ s, n≤T) :
    δ * (∑ i ∈ points, ‖poly s a (z i)‖^2) ≤
      (1 + δ*(4*Real.pi*(T+1))) * ∑ n ∈ s, ‖a n‖^2 := by
  let F := poly s a
  let V := poly s (fun n => a n * freq n)
  let g := fun t => 2*inner ℝ (F t) (V t)
  have cF : Continuous F := polyContinuous _ _
  have cV : Continuous V := polyContinuous _ _
  have cg : Continuous g := continuous_const.mul (cF.inner cV)
  have pt (i : ι) := rightSample (fun t => ‖F t‖^2) g (cF.norm.pow 2) cg
    (fun t => (polyDeriv s a t).norm_sq) (z i) δ hd
  have su := sum_le_sum (s:=points) (fun i _ => pt i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at su
  have a1 := disjointIntegrals points z hd.le start stop separated (fun t => ‖F t‖^2)
    (cF.norm.pow 2) (fun _ => sq_nonneg _)
  have a2 := disjointIntegrals points z hd.le start stop separated (fun t => |g t|)
    cg.abs (fun _ => abs_nonneg _)
  have e := derivativeBudget s a T bound
  change (∫ t in (0:ℝ)..1, |g t|) ≤ _ at e
  have d2 := mul_le_mul_of_nonneg_left (a2.trans e) hd.le
  rw [parseval] at a1
  change δ*(∑ i ∈ points,‖F (z i)‖^2) ≤ _
  nlinarith only [su,a1,d2]

end AdditiveSieve
#print axioms AdditiveSieve.parseval
#print axioms AdditiveSieve.rightSample
#print axioms AdditiveSieve.largeSieve
