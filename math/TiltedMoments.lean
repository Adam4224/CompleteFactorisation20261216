module

public import TiltedEuler
public import SaddleVariation

@[expose] public section

/-! Astra 6.2. First four cumulants of the saddle law, with the mean and
variance identified with the real saddle sum and its derivative. -/
noncomputable section
namespace TiltedMoments
open Finset TiltedEuler DyadicSaddle
open scoped Classical BigOperators

def moment (k : ℕ) (a : ℝ) := ∑'j : ℕ,coefficient a j*(j:ℝ)^(k+1)
def cumulant (y k : ℕ) (β : ℝ) := ∑p∈(y+1).primesBelow,(Real.log p)^(k+1)*moment k (atom β p)
def constant (k : ℕ) := (4/3:ℝ)*(∑'j : ℕ,(j:ℝ)^k*(3/4:ℝ)^j)

theorem each (a : ℝ) (k j : ℕ) (jp : j≠0) :
    coefficient a j*(j:ℝ)^(k+1)=(j:ℝ)^k*a^j := by
  have nz : (j:ℝ)≠0 := by exact_mod_cast jp
  unfold coefficient;rw [pow_succ];field_simp <;> ring

theorem summable {a : ℝ} (az : 0≤a) (ao : a<1) (k : ℕ) :
    Summable (fun j : ℕ => coefficient a j*(j:ℝ)^(k+1)) := by
  let b := fun j : ℕ => (j:ℝ)^k*a^j
  have sb : Summable b := summable_pow_mul_geometric_of_norm_lt_one k
    (by simpa only [Real.norm_eq_abs,abs_of_nonneg az] using ao)
  apply Summable.of_nonneg_of_le _ _ sb
  · intro j;exact mul_nonneg (div_nonneg (pow_nonneg az _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)
  · intro j
    by_cases z : j=0
    · subst j;simp [b,coefficient]
    · exact (each a k j z).le

theorem mean {a : ℝ} (az : 0≤a) (ao : a<1) : moment 0 a=a/(1-a) := by
  have h := hasSum_geometric_of_lt_one az ao
  let f := fun j : ℕ => coefficient a j*(j:ℝ)^((0:ℕ)+1)
  have all : (∑'j,f j)=f 0+∑'j : ℕ,f (j+1) := (summable az ao 0).tsum_eq_zero_add
  have step (j : ℕ) : f (j+1)=a^(j+1) := by rw [show f (j+1)=_ from each a 0 (j+1) (by omega)];simp
  change (∑'j,f j)=_
  rw [all];simp_rw [step,pow_succ,tsum_mul_right,h.tsum_eq]
  simp only [f,coefficient,Nat.cast_zero,div_zero,zero_mul,zero_add]
  ring

theorem variance {a : ℝ} (az : 0≤a) (ao : a<1) : moment 1 a=a/(1-a)^2 := by
  rw [moment,←tsum_coe_mul_geometric_of_norm_lt_one (show ‖a‖<1 by simpa [Real.norm_eq_abs,abs_of_nonneg az] using ao)]
  apply tsum_congr
  intro j
  by_cases z : j=0
  · simp [z,coefficient]
  · simpa only [pow_one] using each a 1 j z

theorem constantNonneg (k : ℕ) : 0≤constant k :=
  mul_nonneg (by norm_num) (tsum_nonneg fun j => by positivity)

theorem controlled {a : ℝ} (az : 0≤a) (aq : a≤3/4) (k : ℕ) : moment k a≤constant k*a := by
  have ao : a<1 := by linarith
  have sb := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) k (r:=3/4) (by norm_num [Real.norm_eq_abs])
  have point (j : ℕ) : coefficient a j*(j:ℝ)^(k+1)≤(4/3*a)*((j:ℝ)^k*(3/4:ℝ)^j) := by
    cases j with
    | zero => simp only [coefficient,Nat.cast_zero,div_zero,zero_mul];positivity
    | succ n =>
      rw [each a k (n+1) (by omega),pow_succ a,pow_succ (3/4:ℝ)]
      have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ az aq n) (mul_nonneg az (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (n+1)) k))
      linarith only [show (4/3*a)*((↑(n+1):ℝ)^k*((3/4:ℝ)^n*(3/4)))=(a*(↑(n+1):ℝ)^k)*(3/4:ℝ)^n by ring,
        show (↑(n+1):ℝ)^k*(a^n*a)=(a*(↑(n+1):ℝ)^k)*a^n by ring,p]
  have h := (summable az ao k).tsum_le_tsum point (sb.mul_left _)
  rw [tsum_mul_left] at h
  exact h.trans_eq (by unfold constant;ring)

theorem atomCap {β : ℝ} (bp : 1/2≤β) {p : ℕ} (pp : p.Prime) : atom β p≤3/4 := by
  have logp := Real.log_nonneg (by exact_mod_cast pp.one_lt.le : (1:ℝ)≤p)
  have one : 1≤Real.exp (β*Real.log p) := Real.one_le_exp (mul_nonneg (by linarith) logp)
  have e := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr bp) logp] : Real.log p≤β*Real.log p+β*Real.log p)
  rw [Real.exp_log (by exact_mod_cast pp.pos),Real.exp_add] at e
  have two : (2:ℝ)≤p := by exact_mod_cast pp.two_le
  have lo : 4/3≤Real.exp (β*Real.log p) := by
    by_contra! h
    have lt := mul_lt_mul'' h h (by linarith only [one]) (by linarith only [one])
    nlinarith only [lt,e,two]
  rw [atom,neg_mul,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith only [lo]

theorem sumMoments (y : ℕ) {β : ℝ} (bp : 0<β) :
    cumulant y 0 β=pressure y β ∧ cumulant y 1 β=curvature y β := by
  have form (p : ℕ) : atom β p=(Real.exp (β*Real.log p))⁻¹ := by rw [atom,neg_mul,Real.exp_neg]
  constructor <;> apply sum_congr rfl <;> intro p hp
  · obtain ⟨z,o⟩ := atomSmall bp (Nat.prime_of_mem_primesBelow hp)
    rw [mean z.le o,form,gram]
    have h : Real.exp (β*Real.log p)≠1 := (Real.one_lt_exp_iff.mpr (mul_pos bp (Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt)))).ne'
    simp only [Nat.zero_add, pow_one]
    field_simp [h,sub_ne_zero.mpr h]
  · obtain ⟨z,o⟩ := atomSmall bp (Nat.prime_of_mem_primesBelow hp)
    rw [variance z.le o,form,bend]
    have h : Real.exp (β*Real.log p)≠1 := (Real.one_lt_exp_iff.mpr (mul_pos bp (Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt)))).ne'
    field_simp [h,sub_ne_zero.mpr h] <;> ring

theorem cumulantBound (y k : ℕ) {β : ℝ} (bp : 1/2≤β) :
    cumulant y k β≤constant k*(Real.log y)^k*pressure y β := by
  rw [cumulant,pressure,mul_sum];apply sum_le_sum
  intro p hp
  have pp := Nat.prime_of_mem_primesBelow hp
  have lp := Real.log_nonneg (by exact_mod_cast pp.one_lt.le : (1:ℝ)≤p)
  have py : p≤y := by have := Nat.lt_of_mem_primesBelow hp;omega
  have lpy := Real.log_le_log (by exact_mod_cast pp.pos) (Nat.cast_le.mpr py : (p:ℝ)≤y)
  have gramLow : Real.log p*atom β p≤gram p β := by
    have a := (localBounds pp bp).1
    rw [tilt,sub_mul,one_mul,Real.exp_sub,Real.exp_log (by exact_mod_cast pp.pos)] at a
    unfold atom;rw [neg_mul,Real.exp_neg];convert a using 1
    field_simp [show (p:ℝ)≠0 by exact_mod_cast pp.ne_zero,Real.exp_ne_zero]
  have m := mul_le_mul_of_nonneg_left (controlled (Real.exp_pos _).le (atomCap bp pp) k) (pow_nonneg lp (k+1))
  apply m.trans
  calc
    _ = constant k*(Real.log p)^k*(Real.log p*atom β p) := by rw [pow_succ];unfold atom;ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp lpy _) (constantNonneg k))
      gramLow (mul_nonneg lp (Real.exp_pos _).le) (mul_nonneg (constantNonneg k) (pow_nonneg (lp.trans lpy) _))

end TiltedMoments
#print axioms TiltedMoments.sumMoments
#print axioms TiltedMoments.cumulantBound
