module

public import HasseOffsetEnergy

@[expose] public section

/-! Astra 6.2. Lower bound for the translated tuple count outside
the middle-frequency exceptional set, including the oscillating low modes. -/
noncomputable section
namespace HasseOffsetSpectrum
open Finset Complex CyclicPrimeWindow PrimeIntervalSupply HasseOffsetEnergy RoundedPrimePhases
open scoped Classical BigOperators

theorem lowPhase {M : ℕ+} {L : ℝ} (lp : 0<L) (a : ℤ) (j : G M)
    (phys : |stride M L*a|≤1) (tiny : |frequency (rep j) L|≤1) :
    0≤(char M ((-(a:G M))*j)).re := by
  have eq : (-(a:G M))*j=((rep j:G M)*((-a:ℤ):G M)) := by rw [castRep];push_cast;ring
  rw [eq,characterRounded M lp]
  let x := frequency (rep j) L*stride M L*((-a:ℤ):ℝ)
  have ax : |x|≤1 := by
    dsimp only [x];rw [Int.cast_neg,mul_assoc,mul_neg,abs_mul,_root_.abs_neg]
    exact (mul_le_mul tiny phys (_root_.abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have cosine : (wave x).re=Real.cos x := by
    rw [wave,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
  rw [show (wave (frequency (rep j) L*stride M L*((-a:ℤ):ℝ))).re=Real.cos x from cosine]
  apply Real.cos_nonneg_of_mem_Icc
  have pi := Real.pi_gt_three
  constructor <;> linarith only [(abs_le.mp ax).1,(abs_le.mp ax).2,pi]

theorem sincSmall {w ξ : ℝ} (wp : 0<w) (large : 1 < |ξ|) {k : ℕ} (two : 2≤k) :
    |sinc (w*ξ)|^k≤(1/w)^k*(1/(_root_.abs ξ))^2 := by
  have p : 0 < |ξ| := by linarith only [large]
  have q := sincFall (w*ξ) (mul_ne_zero wp.ne' (_root_.abs_pos.mp p))
  rw [abs_mul,_root_.abs_of_pos wp,←one_div_mul_one_div_rev (_root_.abs ξ) w] at q
  have small : 1/(_root_.abs ξ)≤1 := (div_le_one p).mpr large.le
  have h := pow_le_pow_left₀ (_root_.abs_nonneg _) q k
  rw [mul_pow] at h
  calc
    _ ≤ (1/(_root_.abs ξ))^k*(1/w)^k := h
    _ = (1/w)^k*(1/(_root_.abs ξ))^k := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (one_div_nonneg.mpr p.le) small two) (by positivity)

theorem lowModel {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty) (J : Finset (G M))
    (base : (0:G M)∈J) {L w : ℝ} (lp : 0<L) (wp : 0<w) (a : ℤ) (phys : |stride M L*a|≤1)
    {k : ℕ} (even : Even k) (two : 2≤k) :
    let f := fun j : G M => frequency (rep j) L
    let model := fun j => (sinc (w*f j):ℂ)
    let cost := (coefficient A 0*(1/w)^k)*∑j∈J.filter (fun j => 1 < |f j|),(1/(_root_.abs (f j)))^2
    coefficient A 0≤(series J (middle A model k) (a:G M)).re+cost := by
  intro f model cost
  let term := fun j : G M => middle A model k j*char M ((-(a:G M))*j)
  let miss := fun j : G M => if 1 < |f j| then (coefficient A 0*(1/w)^k)*(1/(_root_.abs (f j)))^2 else 0
  have point (j : G M) : (if j=0 then coefficient A 0 else 0)≤(term j).re+miss j := by
    have eq : (term j).re=(coefficient A j*sinc (w*f j)^k)*(char M ((-(a:G M))*j)).re := by
      simp only [term,middle,model,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [eq]
    by_cases jz : j=0
    · subst j;simp [miss,f,rep,frequency,sinc]
    rw [if_neg jz]
    have hz := coeffNonneg A j
    by_cases b : 1 < |f j|
    · have est := sincSmall wp b two
      have c := Complex.abs_re_le_norm (char M ((-(a:G M))*j))
      change |(char M ((-(a:G M))*j)).re|≤‖char M ((-(a:G M))*j)‖ at c
      rw [normChar] at c
      have lo := (abs_le.mp c).1
      have mod : |sinc (w*f j)|^k=sinc (w*f j)^k := by
        rw [←_root_.abs_pow,_root_.abs_of_nonneg (even.pow_nonneg _)]
      rw [mod] at est
      have r := mul_le_mul (coeffBound ap j) est (even.pow_nonneg _) (coeffNonneg A 0)
      have l := mul_le_mul_of_nonneg_left lo (mul_nonneg hz (even.pow_nonneg (sinc (w*f j))))
      simp only [miss,if_pos b];nlinarith only [r,l]
    · simp only [miss,if_neg b,add_zero]
      exact mul_nonneg (mul_nonneg hz (even.pow_nonneg _)) (lowPhase lp a j phys (le_of_not_gt b))
  have h := sum_le_sum (s:=J) (fun j _ => point j)
  simp only [sum_ite_eq',base,if_true,sum_add_distrib] at h
  have rest : ∑j∈J,miss j=cost := by
    dsimp only [miss,cost];rw [←sum_filter,mul_sum]
  exact (by simpa only [series,Complex.re_sum,rest,term] using h)

theorem comparison {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty) (J : Finset (G M))
    (P model : G M→ℂ) (k : ℕ) (a : G M) {V E : ℝ} (vz : 1≤V)
    (close : ∀j∈J,‖P j-model j‖≤E) (pb : ∀j∈J,‖P j‖≤V) (mb : ∀j∈J,‖model j‖≤V) :
    ‖series J (middle A P k) a-series J (middle A model k) a‖≤
      (J.card:ℝ)*coefficient A 0*((k:ℝ)*E*V^(k-1)) := by
  rw [series,series,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have bound (j) (hj : j∈J) :
      ‖middle A P k j*char M ((-a)*j)-middle A model k j*char M ((-a)*j)‖≤
        coefficient A 0*((k:ℝ)*E*V^(k-1)) := by
    have h := PrimeWindowLower.powerError vz (pb j hj) (mb j hj) (close j hj) k
    rw [←sub_mul,middle,middle,←mul_sub,norm_mul,norm_mul,normChar,mul_one,
      Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (coeffNonneg A j)]
    exact mul_le_mul (coeffBound ap j) h (norm_nonneg _) (coeffNonneg A 0)
  exact (sum_le_sum bound).trans_eq (by rw [sum_const,nsmul_eq_mul];ring)

theorem outer {M : ℕ+} (A J : Finset (G M)) (P : G M→ℂ) (k : ℕ) (a : G M) {H : ℝ}
    (bd : ∀j∈J,‖P j‖^k≤H) : ‖series J (middle A P k) a‖≤H*∑j∈J,coefficient A j := by
  apply (norm_sum_le _ _).trans;rw [mul_sum]
  apply sum_le_sum;intro j hj
  simp only [middle,norm_mul,norm_pow,normChar,mul_one,Complex.norm_real,Real.norm_eq_abs,
    _root_.abs_of_nonneg (coeffNonneg A j)]
  exact (mul_le_mul_of_nonneg_left (bd j hj) (coeffNonneg A j)).trans_eq (mul_comm _ _)

variable {ι : Type*} [Fintype ι]
theorem translated {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty) (J Q : Finset (G M))
    (nested : J⊆Q) (base : (0:G M)∈J) (wgt : ι→ℝ) (n : ι→G M)
    {L w : ℝ} (lp : 0<L) (wp : 0<w) (a : ℤ) (phys : |stride M L*a|≤1)
    {k : ℕ} (even : Even k) (two : 2≤k) {V E H t : ℝ} (vz : 1≤V) :
    let f := fun j : G M => frequency (rep j) L
    let model := fun j => (sinc (w*f j):ℂ)
    let P := spectrum wgt n
    let error := (J.card:ℝ)*coefficient A 0*((k:ℝ)*E*V^(k-1))
    let loss := (coefficient A 0*(1/w)^k)*∑j∈J.filter (fun j => 1 < |f j|),(1/(_root_.abs (f j)))^2
    (∀j∈J,‖P j-model j‖≤E) → (∀j∈J,‖P j‖≤V) → (∀j∈univ\Q,‖P j‖^k≤H) →
    ‖series (Q\J) (middle A P k) (a:G M)‖≤t →
    error+loss+t+H*(∑j∈univ\Q,coefficient A j)≤coefficient A 0/2 →
    coefficient A 0/2≤shifted A wgt n k (a:G M) := by
  intro f model P error loss close pb hb good budget
  have mb (j) (_ : j∈J) : ‖model j‖≤V := by
    rw [show model j=(sinc (w*f j):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact (sincBound _).trans vz
  have low := lowModel ap J base lp wp a phys even two
  have cmp := comparison ap J P model k (a:G M) vz close pb mb
  have hi := outer A (univ\Q) P k (a:G M) hb
  have sums : series univ (middle A P k) (a:G M)=series (univ\Q) (middle A P k) (a:G M)+
      series (Q\J) (middle A P k) (a:G M)+series J (middle A P k) (a:G M) := by
    dsimp only [series];rw [add_assoc,sum_sdiff nested,sum_sdiff (subset_univ Q)]
  have all := congrArg Complex.re ((shiftedSpectrum ap wgt n k (a:G M)).trans sums)
  simp only [Complex.ofReal_re,Complex.add_re] at all
  have lower (z : ℂ) : -z.re≤‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
  have d := (lower _).trans cmp
  rw [Complex.sub_re] at d
  have g := (lower _).trans good
  have h := (lower _).trans hi
  change coefficient A 0≤(series J (middle A model k) (a:G M)).re+loss at low
  change _≤error at d
  linarith only [low,d,g,h,all,budget]

end HasseOffsetSpectrum
#print axioms HasseOffsetSpectrum.translated
