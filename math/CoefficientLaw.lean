module

public import EvaluationPlane
public import BoundedGaussian

@[expose] public section

/-! Astra 6.2. The original integer coefficient law and its pushforward to
evaluation fibres for bounded, signed numerical tests. -/
noncomputable section
open scoped BigOperators RealInnerProductSpace Classical
namespace CoefficientLaw
open CoefficientFibres GaussianFibres Finset

def raw {k : ℕ} (s : ℝ) (c : Fin k → ℤ) := gaussian s ‖coefficientVector c‖

theorem factor {k : ℕ} (s : ℝ) (c : Fin k → ℤ) : raw s c=∏ j,gaussian s (c j) := by
  unfold raw gaussian
  rw [←Real.exp_sum]
  congr 1
  rw [div_pow,EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs,coefficientComponent,sq_abs,div_pow,←mul_sum,←sum_div]

theorem productSummable {s : ℝ} (h : 1≤s) (k : ℕ) :
    Summable (fun c : Fin k → ℤ => ∏ j,gaussian s (c j)) := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    let m := fun z : ℤ × (Fin k → ℤ) => gaussian s z.1 * ∏j,gaussian s (z.2 j)
    have sm : Summable m := by
      have pos (p : ℤ × (Fin k → ℤ)) : 0≤m p := mul_nonneg (Real.exp_pos _).le
        (prod_nonneg fun _ _ => (Real.exp_pos _).le)
      apply (summable_prod_of_nonneg (f:=m) pos).mpr
      constructor
      · intro z
        exact ih.mul_left (gaussian s z)
      · dsimp only [m]
        simp only [tsum_mul_left]
        exact (BoundedGaussian.summableGaussian h).mul_right _
    have src := ((Fin.consEquiv (fun _ : Fin (k+1) => ℤ)).symm.summable_iff).mpr sm
    convert src using 1
    funext c
    rw [Fin.prod_univ_succ]
    rfl

theorem summable {k : ℕ} {s : ℝ} (h : 1≤s) : Summable (raw (k:=k) s) := by
  change Summable (fun c : Fin k → ℤ => raw s c)
  simpa only [factor] using productSummable h k

theorem boundedMul {α : Type*} {a : α→ℝ} (sa : Summable a) (az : ∀i,0≤a i) (f : α→ℝ)
    (small : ∀i,|f i|≤1) : Summable fun i => a i*f i := by
  apply Summable.of_norm_bounded sa
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (az i)]
  exact mul_le_of_le_one_right (az i) (small i)

def mass {α β : Type*} (a : α→ℝ) (t : α→β) (j : β) := ∑'c : {c // t c=j},a c.val

theorem regroup {α β : Type*} (t : α→β) (a : α→ℝ) (sa : Summable a) (az : ∀i,0≤a i)
    (f : β→ℝ) (hf : ∀j,|f j|≤1) :
    HasSum (fun j => mass a t j * f j) (∑'c,a c*f (t c)) := by
  have hs := boundedMul sa az (fun c => f (t c)) (fun c => hf (t c))
  have sum := hs.hasSum.tsum_fiberwise t
  convert sum using 1
  funext j
  change (∑'c : {c // t c=j},a c.val)*f j=∑'c : {c // t c=j},a c.val*f (t c.val)
  rw [←tsum_mul_right]
  exact tsum_congr (fun c => by rw [c.property])

theorem massSummable {α β : Type*} (t : α→β) (a : α→ℝ) (sa : Summable a) (az : ∀i,0≤a i) :
    Summable (mass a t) := by
  simpa using (regroup t a sa az (fun _ => 1) (by norm_num)).summable

end CoefficientLaw
#print axioms CoefficientLaw.factor
#print axioms CoefficientLaw.summable
#print axioms CoefficientLaw.regroup
