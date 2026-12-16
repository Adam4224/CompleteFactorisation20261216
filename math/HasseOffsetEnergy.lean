module

public import PrimeIntervalSupply

@[expose] public section

/-! Astra 6.2. The finite Parseval and counting argument for the middle
frequencies in (D3), over the whole original cyclic group. -/
noncomputable section
namespace HasseOffsetEnergy
open Finset Complex CyclicPrimeWindow
open scoped Classical BigOperators ComplexConjugate

def series {M : ℕ+} (J : Finset (G M)) (c : G M→ℂ) (a : G M) :=
  ∑j∈J,c j*char M ((-a)*j)

theorem parseval {M : ℕ+} (J : Finset (G M)) (c : G M→ℂ) :
    (∑a : G M,‖series J c a‖^2)=((M:ℕ):ℝ)*∑j∈J,‖c j‖^2 := by
  apply Complex.ofReal_injective
  let term (i j a : G M) := c i*conj (c j)*char M (a*(j-i))
  have per (a : G M) : ((‖series J c a‖^2:ℝ):ℂ)=∑i∈J,∑j∈J,term i j a := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    simp only [series,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    dsimp only [term];rw [conjugate]
    have h : char M (a*(j-i))=char M ((-a)*i)*char M (-((-a)*j)) := by
      rw [←AddChar.map_add_eq_mul];congr 1;ring
    rw [h];ring
  have orth (i j : G M) : (∑a : G M,term i j a)=
      if j=i then c i*conj (c i)*(M:ℕ) else 0 := by
    dsimp only [term];rw [←mul_sum,AddChar.sum_mulShift _ (primitive M),ZMod.card]
    by_cases eq : j=i
    · subst j;simp
    · simp [eq,sub_ne_zero.mpr eq]
  rw [Complex.ofReal_sum]
  simp_rw [per]
  rw [sum_comm]
  conv_lhs => enter [2,i];rw [sum_comm]
  simp_rw [orth]
  simp only [sum_ite_eq',Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,mul_sum]
  apply sum_congr rfl;intro i hi
  simp only [hi,if_true,Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]

def middle {M : ℕ+} (A : Finset (G M)) (P : G M→ℂ) (k : ℕ) (j : G M) :=
  (coefficient A j:ℂ)*P j^k

theorem energy {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty) (J : Finset (G M))
    (P : G M→ℂ) (k : ℕ) {B : ℝ} (bound : ∀j∈J,‖P j‖^k≤B) :
    (∑a : G M,‖series J (middle A P k) a‖^2)≤((M:ℕ):ℝ)*(coefficient A 0*B^2) := by
  rw [parseval]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have point (j) (hj : j∈J) : ‖middle A P k j‖^2≤(coefficient A 0*B^2)*coefficient A j := by
    have h := coeffNonneg A j
    have b := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) k) (bound j hj) 2
    rw [middle,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg h,mul_pow]
    have c : (coefficient A j)^2≤(coefficient A 0)*(coefficient A j) := by
      rw [pow_two];exact mul_le_mul_of_nonneg_right (coeffBound ap j) h
    exact (mul_le_mul c b (sq_nonneg _) (mul_nonneg (coeffNonneg A 0) h)).trans_eq (by ring)
  have h := sum_le_sum point
  rw [←mul_sum] at h
  have sum : (∑j∈J,coefficient A j)≤1 := (sum_le_sum_of_subset_of_nonneg (subset_univ J)
    (fun j _ _ => coeffNonneg A j)).trans_eq (coefficientsSum ap)
  exact h.trans ((mul_le_mul_of_nonneg_left sum (mul_nonneg (coeffNonneg A 0) (sq_nonneg B))).trans_eq (mul_one _))

theorem exceptional {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty) (J : Finset (G M))
    (P : G M→ℂ) (k : ℕ) {B t : ℝ} (tz : 0≤t)
    (bound : ∀j∈J,‖P j‖^k≤B) :
    let bad := univ.filter (fun a => t<‖series J (middle A P k) a‖)
    (bad.card:ℝ)*t^2≤((M:ℕ):ℝ)*(coefficient A 0*B^2) := by
  intro bad
  calc
    _ = ∑_a∈bad,t^2 := by simp
    _ ≤ ∑a∈bad,‖series J (middle A P k) a‖^2 := sum_le_sum (fun a ha =>
      pow_le_pow_left₀ tz (mem_filter.mp ha).2.le 2)
    _ ≤ ∑a : G M,‖series J (middle A P k) a‖^2 := sum_le_sum_of_subset_of_nonneg
      (subset_univ bad) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := energy ap J P k bound

variable {ι : Type*} [Fintype ι]
def shifted {M : ℕ+} (A : Finset (G M)) (w : ι→ℝ) (n : ι→G M) (k : ℕ) (a : G M) : ℝ :=
  ∑v : Fin k→ι,(∏i,w (v i))*tent A ((∑i,n (v i))-a)

theorem shiftedSpectrum {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty)
    (w : ι→ℝ) (n : ι→G M) (k : ℕ) (a : G M) :
    (shifted A w n k a:ℂ)=series univ (middle A (CyclicPrimeWindow.spectrum w n) k) a := by
  unfold shifted series CyclicPrimeWindow.spectrum middle
  push_cast
  simp_rw [inversion ap,Fintype.sum_pow,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro v _
  rw [prod_mul_distrib,show j*((∑i,n (v i))-a)=(∑i,j*n (v i))+(-a)*j by rw [mul_sub,mul_sum];ring,
    AddChar.map_add_eq_mul,charSum]
  ring

end HasseOffsetEnergy
#print axioms HasseOffsetEnergy.parseval
#print axioms HasseOffsetEnergy.exceptional
#print axioms HasseOffsetEnergy.shiftedSpectrum
