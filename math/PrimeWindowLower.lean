module

public import CyclicPrimeWindow

@[expose] public section

/-! Astra 6.2. Error terms of the three frequency ranges for the true
ordered-tuple count. Only frequencies in the first two ranges need the
prime-sum estimate. -/
noncomputable section
namespace PrimeWindowLower
open Finset CyclicPrimeWindow Complex
open scoped BigOperators Classical

theorem powerError {z a : ℂ} {V E : ℝ} (vz : 1≤V) (za : ‖z‖≤V) (aa : ‖a‖≤V)
    (err : ‖z-a‖≤E) (k : ℕ) :
    ‖z^k-a^k‖≤(k:ℝ)*E*V^(k-1) := by
  have vp : 0≤V := zero_le_one.trans vz
  have ep : 0≤E := (norm_nonneg _).trans err
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simpa using err
    | succ l =>
      let n := l+1
      have eq : z^(n+1)-a^(n+1)=(z^n-a^n)*z+a^n*(z-a) := by simp only [pow_succ z n,pow_succ a n];ring
      calc
        _ = ‖(z^n-a^n)*z+a^n*(z-a)‖ := congrArg norm eq
        _ ≤ ‖(z^n-a^n)*z‖+‖a^n*(z-a)‖ := norm_add_le _ _
        _ ≤ ((n:ℝ)*E*V^l)*V+V^n*E := by
          simp only [norm_mul,norm_pow a]
          exact add_le_add (mul_le_mul (by simpa only [Nat.add_sub_cancel] using ih) za (norm_nonneg _)
            (by positivity)) (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) aa _) err (norm_nonneg _) (pow_nonneg vp _))
        _ = _ := by dsimp only [n];simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel];rw [pow_succ];ring

variable {ι : Type*} [Fintype ι]
theorem spectralMass {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty)
    (w : ι→ℝ) (n : ι→G M) (k : ℕ) (even : Even k)
    (low high : Finset (G M)) (base : (0:G M)∈low) (model : G M→ℝ) (model0 : model 0=1)
    {V E B U : ℝ} (vz : 1≤V) (ez : 0≤E) (bz : 0≤B) (uz : 0≤U)
    (close : ∀j∈low,‖spectrum w n j-(model j:ℂ)‖≤E)
    (localP : ∀j∈low,‖spectrum w n j‖≤V) (shape : ∀j∈low,|model j|≤V)
    (middle : ∀j, j∉low → j∉high → ‖spectrum w n j‖^k≤B)
    (outside : ∀j∈high,‖spectrum w n j‖^k≤U) :
    coefficient A 0≤weightedTuples A w n k+
      (low.card:ℝ)*coefficient A 0*((k:ℝ)*E*V^(k-1))+B+U*(∑j∈high,coefficient A j) := by
  let h := coefficient A
  let P := spectrum w n
  let e := (k:ℝ)*E*V^(k-1)
  have hz (j) : 0≤h j := coeffNonneg A j
  have epos : 0≤e := by dsimp [e];positivity
  have localBd (j) (hj : j∈low) : model j^k≤(P j^k).re+e := by
    have r := powerError vz (localP j hj) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using shape j hj)
      (close j hj) k
    have m := (Complex.re_le_norm (((model j:ℂ)^k)-(P j)^k)).trans
      (show ‖((model j:ℂ)^k)-(P j)^k‖≤e by simpa only [norm_sub_rev ((model j:ℂ)^k)] using r)
    rw [Complex.sub_re,←Complex.ofReal_pow,Complex.ofReal_re] at m
    linarith only [m]
  have bound (j : G M) :
      (if j=0 then h 0 else 0)≤
      h j*(P j^k).re+(if j∈low then h 0*e else 0)+h j*B+(if j∈high then U*h j else 0) := by
    have top : 0≤(if j∈high then U*h j else 0) := by split;exact mul_nonneg uz (hz j);exact le_rfl
    have mid := mul_nonneg (hz j) bz
    by_cases mem : j∈low
    · rw [if_pos mem]
      have b := mul_le_mul_of_nonneg_left (localBd j mem) (hz j)
      have o : h j*e≤h 0*e := mul_le_mul_of_nonneg_right (coeffBound ap j) epos
      by_cases jz : j=0
      · subst j;rw [if_pos rfl];simp only [model0,one_pow,mul_one] at b
        linarith only [b,mid,top]
      · rw [if_neg jz]
        nlinarith only [b,o,mid,top,mul_nonneg (hz j) (even.pow_nonneg (model j))]
    · have jn : j≠0 := fun eq => mem (eq ▸ base)
      rw [if_neg jn,if_neg mem,add_zero]
      have abs := Complex.abs_re_le_norm (P j^k)
      change |(P j^k).re|≤‖P j^k‖ at abs
      rw [norm_pow] at abs
      by_cases hi : j∈high
      · rw [if_pos hi]
        have o : -(P j^k).re≤U := (neg_le_abs _).trans (abs.trans (outside j hi))
        nlinarith only [mid,mul_le_mul_of_nonneg_left o (hz j)]
      · rw [if_neg hi,add_zero]
        have o : -(P j^k).re≤B := (neg_le_abs _).trans (abs.trans (middle j mem hi))
        linarith only [mul_le_mul_of_nonneg_left o (hz j)]
  have f := congrArg Complex.re (tupleExpansion ap w n k)
  change weightedTuples A w n k=(∑j : G M,(h j:ℂ)*(P j)^k).re at f
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at f
  have z := sum_le_sum (s := univ) (fun j _ => bound j)
  have ls : (∑j : G M,if j∈low then h 0*e else 0)=(low.card:ℝ)*(h 0*e) := by
    rw [←sum_filter];simp
  have hs : (∑j : G M,if j∈high then U*h j else 0)=U*∑j∈high,h j := by
    rw [←sum_filter];simp [mul_sum]
  simp only [sum_add_distrib,ls,hs,←sum_mul,←f,sum_ite_eq',mem_univ,if_true] at z
  have all : ∑j : G M,h j=1 := coefficientsSum ap
  rw [all,one_mul] at z
  simpa only [h,e,mul_assoc] using z

end PrimeWindowLower
#print axioms PrimeWindowLower.powerError
#print axioms PrimeWindowLower.spectralMass
