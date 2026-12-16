module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Uniform partial summation for the twisted prime prefix in
(D2). The bound costs a reciprocal square root of the lower endpoint,
independently of the ratio of the endpoints or the twisting frequency. -/
noncomputable section
namespace PrimeAbel
open Finset Complex
open scoped Classical BigOperators

def weighted (F : ℕ→ℂ) (a b : ℕ) :=
  ∑j∈Ico a b,(F (j+1)-F j)/((j+1:ℕ):ℂ)
def defect (F : ℕ→ℂ) (j : ℕ) :=
  F j*((((1:ℝ)/j-1/(j+1:ℕ)):ℝ):ℂ)

theorem identity (F : ℕ→ℂ) (a b : ℕ) (ab : a≤b) :
    weighted F a b=F b/(b:ℂ)-F a/(a:ℂ)+∑j∈Ico a b,defect F j := by
  induction b,ab using Nat.le_induction with
  | base => simp [weighted]
  | succ k h ih =>
    unfold weighted at *
    rw [sum_Ico_succ_top h,sum_Ico_succ_top h,ih]
    unfold defect;push_cast;ring

theorem weightedSub (F G : ℕ→ℂ) (a b : ℕ) :
    weighted F a b-weighted G a b=weighted (fun i => F i-G i) a b := by
  unfold weighted;rw [←sum_sub_distrib];apply sum_congr rfl;intro i _;ring

def recip (i : ℕ) : ℝ := 1/Real.sqrt i

theorem endpoint {F : ℕ→ℂ} {W : ℝ} {n : ℕ} (np : 0<n) (bound : ‖F n‖≤W*Real.sqrt n) :
    ‖F n/(n:ℂ)‖≤W*recip n := by
  have p : (0:ℝ)<n := Nat.cast_pos.mpr np
  have q := Real.sqrt_pos.mpr p
  have norm : ‖(n:ℂ)‖=(n:ℝ) := Complex.norm_natCast _
  rw [norm_div,norm]
  apply (div_le_div_of_nonneg_right bound p.le).trans_eq
  unfold recip
  apply (div_eq_iff p.ne').mpr
  field_simp [q.ne']
  nlinarith only [congrArg (W*·) (Real.sq_sqrt p.le)]

theorem price {n : ℕ} (np : 0<n) :
    Real.sqrt n*(1/(n:ℝ)-1/((n+1:ℕ):ℝ))≤2*(recip n-recip (n+1)) := by
  let a := Real.sqrt (n:ℝ)
  let b := Real.sqrt ((n+1:ℕ):ℝ)
  have ap : 0<a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr np)
  have bp : 0<b := Real.sqrt_pos.mpr (by positivity)
  have eq : (n:ℝ)=a^2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  have eq' : ((n+1:ℕ):ℝ)=b^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  change a*(1/(n:ℝ)-1/((n+1:ℕ):ℝ))≤2*(1/a-1/b)
  rw [eq,eq']
  apply (mul_le_mul_iff_left₀ (mul_pos ap (sq_pos_of_pos bp))).mp
  have l : a*(1/a^2-1/b^2)*(a*b^2)=b^2-a^2 := by field_simp [ap.ne',bp.ne'] <;> ring
  have r : 2*(1/a-1/b)*(a*b^2)=2*b^2-2*a*b := by field_simp [ap.ne',bp.ne'] <;> ring
  rw [l,r];nlinarith only [sq_nonneg (b-a)]

theorem single {F : ℕ→ℂ} {n : ℕ} {W : ℝ} (np : 0<n) (wz : 0≤W)
    (bound : ‖F n‖≤W*Real.sqrt n) : ‖defect F n‖≤2*W*(recip n-recip (n+1)) := by
  have p : (0:ℝ)<n := Nat.cast_pos.mpr np
  have inc : (n:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
  have z := sub_nonneg.mpr (one_div_le_one_div_of_le p inc)
  unfold defect;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg z]
  have a := mul_le_mul_of_nonneg_right bound z
  have b := mul_le_mul_of_nonneg_left (price np) wz
  linarith only [a,b]

theorem telescope (a b : ℕ) (ab : a≤b) :
    (∑j∈Ico a b,(recip j-recip (j+1)))=recip a-recip b := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ k h ih => rw [sum_Ico_succ_top h,ih];ring

theorem intervalError (F G : ℕ→ℂ) {a b : ℕ} (ap : 0<a) (ab : a≤b) {W : ℝ} (wz : 0≤W)
    (comparison : ∀n∈Icc a b, ‖F n-G n‖≤W*Real.sqrt n) :
    ‖weighted F a b-weighted G a b‖≤4*W*recip a := by
  let H := fun n => F n-G n
  have p (n) (h₁ : a≤n) (h₂ : n≤b) : ‖H n‖≤W*Real.sqrt n := comparison n (mem_Icc.mpr ⟨h₁,h₂⟩)
  have A := endpoint ap (p a le_rfl ab)
  have B := endpoint (ap.trans_le ab) (p b ab le_rfl)
  have s := (norm_sum_le (Ico a b) (defect H)).trans
    (sum_le_sum (s := Ico a b) (fun i hi => single (ap.trans_le (mem_Ico.mp hi).1) wz
      (p i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le)))
  rw [←mul_sum,telescope a b ab] at s
  rw [weightedSub,identity _ _ _ ab]
  change ‖H b/(b:ℂ)-H a/(a:ℂ)+∑j∈Ico a b,defect H j‖≤_
  apply (norm_add_le _ _).trans
  apply ((add_le_add (norm_sub_le _ _) s)).trans
  have bz : 0≤recip b := by unfold recip;positivity
  have az : 0≤recip a := by unfold recip;positivity
  nlinarith only [A,B,mul_nonneg wz bz,mul_nonneg wz az]

end PrimeAbel
#print axioms PrimeAbel.identity
#print axioms PrimeAbel.intervalError
