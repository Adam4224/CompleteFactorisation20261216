module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. An explicit uniform upper bound for the tilted finite Euler
products at the small-pattern cutoff. No prime number theorem is used. -/
open Finset Real
open scoped BigOperators
namespace SmoothEuler

noncomputable def euler (z : ℕ) (r : ℝ) := ∏ p ∈ (z+1).primesBelow, (1-(p:ℝ)^r)⁻¹

theorem localPositive {p : ℕ} (hp : p.Prime) {r : ℝ} (hr : r<0) : 0 < 1-(p:ℝ)^r :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hr)

theorem eulerPos (z : ℕ) {r : ℝ} (hr : r<0) : 0 < euler z r :=
  prod_pos fun _ hp => inv_pos.mpr (localPositive (Nat.prime_of_mem_primesBelow hp) hr)

theorem eulerSum (z : ℕ) {r : ℝ} (hr : r<0) :
    HasSum (fun m : (z+1).smoothNumbers => ((m:ℕ):ℝ)^r) (euler z r) := by
  let f := fun n : ℕ => (n:ℝ)^r
  have shift (p e : ℕ) : f (p^e) = ((p:ℝ)^r)^e := by
    dsimp only [f]; rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg p),
      mul_comm (e:ℝ), Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  have gp (p : ℕ) (hp : p.Prime) := hasSum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) r)
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hr)
  have decomp := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=f) (by simp [f]) (fun {m n} _ => by simp only [f,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)])
    (fun {p} hp => by
      simp_rw [shift,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)]
      exact (gp p hp).summable) (z+1)).2
  convert decomp using 1
  unfold euler
  apply prod_congr rfl; intro p hp
  simp_rw [shift]; exact (gp p (Nat.prime_of_mem_primesBelow hp)).tsum_eq.symm

theorem finiteEuler (s : Finset ℕ) (z : ℕ) (sm : ∀ n ∈ s, n ∈ (z+1).smoothNumbers)
    {r : ℝ} (hr : r<0) : ∑ n ∈ s,(n:ℝ)^r ≤ euler z r := by
  classical
  have es := eulerSum z hr
  let f := fun n : ℕ => (n:ℝ)^r
  have bound := Summable.sum_le_tsum s (f:=((z+1).smoothNumbers.indicator f))
    (fun n _ => Set.indicator_nonneg (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) n)
    (summable_subtype_iff_indicator.mp es.summable)
  rw [← _root_.tsum_subtype,es.tsum_eq] at bound
  exact le_trans (le_of_eq (sum_congr rfl fun n hn => (Set.indicator_of_mem (sm n hn) f).symm)) bound

theorem zetaBound {t : ℝ} (ht : 0<t) :
    ∑' n : ℕ, (n:ℝ)^(-1-t) ≤ 1 + 1/t := by
  have hs : 1<1+t := by linarith
  have pos : 0 ≤ ZetaAsymptotics.termTSum (1+t) :=
    tsum_nonneg fun n => ZetaAsymptotics.term_nonneg (n+1) _
  have estimate := ZetaAsymptotics.zeta_limit_aux1 hs
  have summ : Summable (fun n : ℕ => (n:ℝ)^(-1-t)) := Real.summable_nat_rpow.mpr (by linarith)
  have shift (n : ℕ) : ((n+1:ℕ):ℝ)^(-1-t) = 1 / (n+1:ℝ)^(1+t) := by
    rw [show -1-t=-(1+t) by ring,Real.rpow_neg (by positivity),one_div,Nat.cast_add,Nat.cast_one]
  rw [summ.tsum_eq_zero_add]
  simp only [Nat.cast_zero,Real.zero_rpow (by linarith : -1-t ≠ 0),zero_add]
  simp_rw [shift]
  rw [add_sub_cancel_left] at estimate
  nlinarith only [estimate,mul_nonneg (show 0≤1+t by linarith) pos]

theorem rightEuler (z : ℕ) {t : ℝ} (ht : 0<t) : euler z (-1-t) ≤ 1+1/t := by
  have hr : -1-t < 0 := by linarith
  rw [← (eulerSum z hr).tsum_eq]
  exact (Summable.tsum_subtype_le (fun n : ℕ => (n:ℝ)^(-1-t)) (z+1).smoothNumbers
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.summable_nat_rpow.mpr (by linarith))).trans (zetaBound ht)

theorem reciprocalLower (z : ℕ) {r : ℝ} (hr : r<0) :
    ∑ p ∈ (z+1).primesBelow, (p:ℝ)^r ≤ Real.log (euler z r) := by
  rw [euler,Real.log_prod (fun _ hp => inv_ne_zero (localPositive (Nat.prime_of_mem_primesBelow hp) hr).ne')]
  apply sum_le_sum; intro p hp
  rw [Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos (localPositive (Nat.prime_of_mem_primesBelow hp) hr)]

noncomputable def tiltConstant (L : ℝ) := Real.exp (2*L) / (1 - (2:ℝ)^(-(1/2:ℝ)))

/-- For t=c/log(2z), any fixed c>0, the Euler product of weights p^(-1+t)
costs at most a fixed power of 1+1/t, uniformly throughout all larger z. -/
theorem tilted (z : ℕ) {t L : ℝ} (ht : 0<t) (tiny : t≤1/2)
    (scale : t*Real.log (2*(z:ℝ)) ≤ L) :
    euler z (-1+t) ≤ (1+1/t)^(tiltConstant L) := by
  let b := (2:ℝ)^(-(1/2:ℝ))
  have b1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have bpos : 0<1-b := sub_pos.mpr b1
  have cp : 0≤tiltConstant L := div_nonneg (Real.exp_pos _).le bpos.le
  have rneg : -1+t<0 := by linarith
  have tneg : -1-t<0 := by linarith
  have each (p : ℕ) (hp : p ∈ (z+1).primesBelow) :
      Real.log (1-(p:ℝ)^(-1+t))⁻¹ ≤ tiltConstant L * (p:ℝ)^(-1-t) := by
    have pp := Nat.prime_of_mem_primesBelow hp
    have pp0 : 0<(p:ℝ) := by exact_mod_cast pp.pos
    have p2 : (2:ℝ)≤p := by exact_mod_cast pp.two_le
    have pz : (p:ℝ) ≤ z := by exact_mod_cast Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow hp)
    let v := (p:ℝ)^(-1+t)
    have vpos : 0≤v := Real.rpow_nonneg pp0.le _
    have vb : v ≤ b := (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤(p:ℝ)) (by linarith : -1+t ≤ -(1/2:ℝ))).trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) p2 (by norm_num))
    have vp : 0<1-v := by linarith
    have factor : v ≤ Real.exp (2*L) * (p:ℝ)^(-1-t) := by
      have logp := Real.log_le_log pp0 (show (p:ℝ)≤2*(z:ℝ) by linarith)
      have ps : (p:ℝ)^(2*t) ≤ Real.exp (2*L) := by
        rw [Real.rpow_def_of_pos pp0,Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left logp ht.le]
      have eq : v=(p:ℝ)^(2*t)*(p:ℝ)^(-1-t) := by
        rw [← Real.rpow_add pp0]; dsimp only [v]; congr 1; ring
      rw [eq]; exact mul_le_mul_of_nonneg_right ps (Real.rpow_nonneg pp0.le _)
    change Real.log (1-v)⁻¹ ≤ _
    have first := Real.log_le_sub_one_of_pos (inv_pos.mpr vp)
    have rat : (1-v)⁻¹-1 = v/(1-v) := by field_simp; ring
    rw [rat] at first
    apply first.trans
    calc
      v/(1-v) ≤ v/(1-b) := div_le_div_of_nonneg_left vpos bpos (by linarith)
      _ ≤ (Real.exp (2*L)*(p:ℝ)^(-1-t))/(1-b) := div_le_div_of_nonneg_right factor bpos.le
      _ = _ := by dsimp only [tiltConstant,b]; ring
  have all := sum_le_sum each
  rw [← Real.log_prod (fun _ hp => inv_ne_zero (localPositive (Nat.prime_of_mem_primesBelow hp) rneg).ne'),
    ← mul_sum] at all
  have compare := (reciprocalLower z tneg).trans (Real.log_le_log (eulerPos z tneg) (rightEuler z ht))
  have hlog := all.trans (mul_le_mul_of_nonneg_left compare cp)
  have logResult := Real.exp_le_exp.mpr hlog
  change Real.exp (Real.log (euler z (-1+t))) ≤ _ at logResult
  rw [Real.exp_log (eulerPos z rneg),mul_comm (tiltConstant L),← Real.rpow_def_of_pos (by positivity)] at logResult
  exact logResult

end SmoothEuler
#print axioms SmoothEuler.eulerSum
#print axioms SmoothEuler.finiteEuler
#print axioms SmoothEuler.tilted
