module

public import EulerLogBound
public import PrimePowerRemoval

@[expose] public section

/-! Astra 6.2. Actual twisted character prime sums with a monotone
Abel weight on an arbitrary integer interval. The Mangoldt input is
under the original law and all bounds are uniform in the twist. -/
noncomputable section
namespace EulerPrimeShells
open Finset Complex CharacterPhases SmoothEulerSeries PrimePowerRemoval RoundedPrimePhases
open scoped BigOperators Classical

def line (σ t : ℝ) : ℂ := (σ:ℂ)+(t:ℂ)*I
def primePrefix {m : ℕ} (χ : Character m) (t : ℝ) := partialSum (fun j => χ (j:ZMod m)*ordinary (-t) j)
def mangoldtPrefix {m : ℕ} (χ : Character m) (t : ℝ) := partialSum (fun j => χ (j:ZMod m)*mangoldt (-t) j)
def scale (σ : ℝ) (n : ℕ) := (n:ℝ)^(-σ)/Real.log n
def primeSeries {m : ℕ} (χ : Character m) (σ t : ℝ) (p : ℕ) := if p.Prime then coefficient χ (line σ t) p else 0

theorem removePowers {m : ℕ} (χ : Character m) (t : ℝ) {n : ℕ} (np : 0<n) :
    ‖primePrefix χ t n‖≤‖mangoldtPrefix χ t n‖+Real.sqrt n*(Nat.log 2 n:ℕ)*Real.log n := by
  have h := weightedError (fun j => χ (j:ZMod m)) (fun j => χ.norm_le_one _) (-t) np
  change ‖mangoldtPrefix χ t n-primePrefix χ t n‖≤_ at h
  have q := norm_sub_le (mangoldtPrefix χ t n) (mangoldtPrefix χ t n-primePrefix χ t n)
  rw [sub_sub_cancel] at q
  exact q.trans (add_le_add_right h _)

theorem stepPrime {m : ℕ} (χ : Character m) (σ t : ℝ) (n : ℕ) :
    (primePrefix χ t (n+1)-primePrefix χ t n)*(scale σ (n+1):ℂ)=primeSeries χ σ t (n+1) := by
  unfold primePrefix;rw [step]
  by_cases pp : (n+1).Prime
  · let p := n+1
    have lp : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast pp.one_lt)
    have px : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr pp.pos.ne'
    simp only [ordinary,pp,if_true,primeSeries]
    change χ (p:ZMod m)*((↑(Real.log (p:ℝ)):ℂ)*wave (-t*Real.log p))*(scale σ p:ℂ)=
      χ (p:ZMod m)*(p:ℂ)^(-line σ t)
    rw [scale,Complex.ofReal_div,Complex.ofReal_cpow (Nat.cast_nonneg p),Complex.ofReal_natCast]
    dsimp only [wave]
    rw [Complex.cpow_def_of_ne_zero px,Complex.cpow_def_of_ne_zero px,←Complex.ofReal_natCast,
      ←Complex.ofReal_log (Nat.cast_nonneg p)]
    have eq : (↑(Real.log (p:ℝ)):ℂ)*(-line σ t)=
      (↑(-t*Real.log (p:ℝ)):ℂ)*I+(↑(Real.log (p:ℝ)):ℂ)*(↑(-σ):ℂ) := by unfold line;push_cast;ring
    rw [eq,Complex.exp_add]
    have nz := Complex.ofReal_ne_zero.mpr lp.ne'
    generalize (↑(Real.log (p:ℝ)):ℂ)=v at nz ⊢
    push_cast
    field_simp [nz] <;> ring
  · simp [ordinary,primeSeries,pp]

theorem scaleMono {σ : ℝ} (sz : 0≤σ) {a b : ℕ} (a₂ : 2≤a) (ab : a≤b) :
    0≤scale σ b ∧ scale σ b≤scale σ a := by
  have ap : (1:ℝ)<a := by exact_mod_cast (show 1<a from a₂)
  have ab' : (a:ℝ)≤b := Nat.cast_le.mpr ab
  have lo := Real.log_pos ap
  have lh := Real.log_le_log (by positivity : 0<(a:ℝ)) ab'
  unfold scale
  exact ⟨div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (lo.le.trans lh),
    div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_le_rpow_of_nonpos (by positivity) ab' (neg_nonpos.mpr sz)) lo lh⟩

theorem abel (F : ℕ→ℂ) (w : ℕ→ℝ) {a b : ℕ} (ab : a≤b) :
    (∑j∈Ico a b,(F (j+1)-F j)*(w (j+1):ℂ))=
      F b*(w b:ℂ)-F a*(w a:ℂ)+∑j∈Ico a b,F j*((w j-w (j+1):ℝ):ℂ) := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [sum_Ico_succ_top h,sum_Ico_succ_top h,ih];push_cast;ring

theorem shell {m : ℕ} (χ : Character m) {σ : ℝ} (sz : 0≤σ) (t : ℝ) {a b : ℕ} (a₂ : 2≤a)
    (ab : a≤b) {M : ℝ} (bound : ∀j∈Icc a b,‖primePrefix χ t j‖≤M) :
    ‖∑p∈Ioc a b,primeSeries χ σ t p‖≤2*M*scale σ a := by
  let w := scale σ
  let F := primePrefix χ t
  have shape : (∑p∈Ioc a b,primeSeries χ σ t p)=∑j∈Ico a b,(F (j+1)-F j)*(w (j+1):ℂ) := by
    clear bound
    induction b,ab using Nat.le_induction with
    | base => simp
    | succ j h ih => rw [sum_Ioc_succ_top h,sum_Ico_succ_top h,ih];congr 1;exact (stepPrime χ σ t j).symm
  have diff (j : ℕ) (hj : j∈Ico a b) := sub_nonneg.mpr (scaleMono sz (a₂.trans (mem_Ico.mp hj).1) (Nat.le_succ j)).2
  have costs := (norm_sum_le (Ico a b) (fun j => F j*((w j-w (j+1):ℝ):ℂ))).trans
    (sum_le_sum (s := Ico a b) (g := fun j => M*(w j-w (j+1))) (fun j hj => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (diff j hj)]
      exact mul_le_mul_of_nonneg_right (bound j (mem_Icc.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.le⟩)) (diff j hj)))
  have tel : (∑j∈Ico a b,(w j-w (j+1)))=w a-w b := by
    clear costs diff shape bound
    induction b,ab using Nat.le_induction with
    | base => simp
    | succ j h ih => rw [sum_Ico_succ_top h,ih];ring
  rw [←mul_sum,tel] at costs
  have endBound (j) (hj : j∈Icc a b) : ‖F j*(w j:ℂ)‖≤M*w j := by
    have z := (scaleMono sz a₂ (mem_Icc.mp hj).1).1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg z]
    exact mul_le_mul_of_nonneg_right (bound j hj) z
  rw [shape,abel F w ab]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) costs).trans
  have A := endBound a (mem_Icc.mpr ⟨le_rfl,ab⟩)
  have B := endBound b (mem_Icc.mpr ⟨ab,le_rfl⟩)
  change _≤2*M*w a
  linarith only [A,B]

end EulerPrimeShells
#print axioms EulerPrimeShells.removePowers
#print axioms EulerPrimeShells.shell
