module

public import KalaiWork
public import PrimeHarmonic
public import SmoothEuler

@[expose] public section

/-! Astra 6.2. An explicit reciprocal acceptance bound for Kalai's
exact uniform factored-integer sampler, counting all primes. -/
noncomputable section
namespace KalaiAcceptance
open Real Finset SmoothEuler KalaiProductLaw
open scoped BigOperators Classical

theorem reciprocal (m : ℕ) : (constant m)⁻¹=euler m (-1) := by
  induction m with
  | zero => simp [constant,euler,Nat.primesBelow_succ,Nat.primesBelow_zero,Nat.not_prime_zero]
  | succ m ih =>
    have fresh : m+1∉(m+1).primesBelow := by simp [Nat.mem_primesBelow]
    rw [constant,euler,Nat.primesBelow_succ (m+1)]
    split_ifs with pp
    · rw [mul_inv_rev,prod_insert fresh,ih,Nat.cast_add_one]
      simp [rpow_neg_one,one_div,euler]
    · exact ih

theorem localLoss {p t : ℝ} (p2 : 2≤p) (tp : 0<t) :
    log ((1-p^(-1:ℝ))⁻¹)-log ((1-p^(-1-t))⁻¹)≤2*t*(log p/p) := by
  have pp : 0<p := by linarith only [p2]
  have lg : 0≤log p := log_nonneg (by linarith only [p2])
  let x := t*log p
  have xz : 0≤x := mul_nonneg tp.le lg
  have dz : 0<p-1 := by linarith only [p2]
  have rp : p^(-1-t)=p⁻¹*exp (-x) := by
    rw [sub_eq_add_neg,rpow_add pp,rpow_neg_one,rpow_def_of_pos pp]
    dsimp only [x];congr 2;ring
  have el : exp (-x)≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr xz)
  have den : 0<1-p⁻¹ := by rw [←one_div];exact sub_pos.mpr ((div_lt_one pp).mpr (by linarith only [p2]))
  have num : 0<1-p⁻¹*exp (-x) := by
    have q := mul_le_mul_of_nonneg_left el (inv_nonneg.mpr pp.le)
    linarith only [q,den]
  rw [rpow_neg_one,rp,log_inv,log_inv,show -log (1-p⁻¹)- -log (1-p⁻¹*exp (-x))=
    log (1-p⁻¹*exp (-x))-log (1-p⁻¹) by ring,←log_div num.ne' den.ne']
  have b := log_le_sub_one_of_pos (div_pos num den)
  have eq : (1-p⁻¹*exp (-x))/(1-p⁻¹)-1=(1-exp (-x))/(p-1) := by
    field_simp [pp.ne',den.ne',dz.ne'] <;> ring
  rw [eq] at b
  have l : 1-exp (-x)≤x := by linarith only [add_one_le_exp (-x)]
  apply b.trans ((div_le_div_of_nonneg_right l dz.le).trans ?_)
  change x/(p-1)≤_
  rw [show 2*t*(log p/p)=2*x/p by dsimp only [x];ring]
  apply (div_le_div_iff₀ dz pp).mpr
  nlinarith only [mul_le_mul_of_nonneg_left p2 xz]

theorem trials (M : ℕ) (wide : 4≤M) :
    (constant M)⁻¹≤exp 4*(1+log (M:ℝ)) := by
  let t := 1/log (M:ℝ)
  have m4 : (4:ℝ)≤M := by exact_mod_cast wide
  have lp : 0<log (M:ℝ) := log_pos (by linarith only [m4])
  have tp : 0<t := one_div_pos.mpr lp
  have l4 : log 4≤log (M:ℝ) := log_le_log (by norm_num) m4
  have sum := sum_le_sum (s:=(M+1).primesBelow) (fun p hp =>
    localLoss (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le : (2:ℝ)≤p) tp)
  have ez (a : ℝ) (an : a<0) : log (euler M a)=
      ∑p∈(M+1).primesBelow,log ((1-(p:ℝ)^a)⁻¹) :=
    log_prod (fun p hp => inv_ne_zero (localPositive (Nat.prime_of_mem_primesBelow hp) an).ne')
  rw [sum_sub_distrib,←ez (-1) (by norm_num),←ez (-1-t) (by linarith only [tp]),←mul_sum] at sum
  have harm := PrimeHarmonic.upper M (by omega)
  have loss := mul_le_mul_of_nonneg_left harm (by linarith only [tp] : 0≤2*t)
  have loss4 : 2*t*(log (M:ℝ)+log 4)≤4 := by
    dsimp only [t];rw [mul_one_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ lp).mpr;linarith only [l4]
  change log (euler M (-1))-log (euler M (-1-t))≤2*t*PrimeHarmonic.H M at sum
  have bound := exp_le_exp.mpr (show log (euler M (-1))≤4+log (euler M (-1-t)) by linarith only [sum,loss,loss4])
  rw [exp_log (eulerPos _ (by norm_num)),exp_add,exp_log (eulerPos _ (by linarith only [tp]))] at bound
  rw [reciprocal]
  have aux := mul_le_mul_of_nonneg_left (rightEuler M tp) (exp_pos 4).le
  simpa only [t,one_div_one_div] using bound.trans aux

end KalaiAcceptance
#print axioms KalaiAcceptance.trials
