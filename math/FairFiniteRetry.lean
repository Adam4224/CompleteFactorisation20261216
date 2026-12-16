module

public import FairCursorProduct

@[expose] public section

/-! Astra 6.2. A finite retry on one fair tape. The common mass of discarded
calls cancels when comparing a particular returned value with a uniform law. -/
noncomputable section
namespace FairFiniteRetry
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct
open scoped BigOperators

def miss {α : Type*} (z : Option α) : ℝ := if z.isSome then 0 else 1

def retry (r : Reader (Option α)) : ℕ→Reader (Option α)
  | 0 => .done none
  | n+1=>r.bind fun z=>match z with | none=>retry r n | some a=>.done (some a)

theorem native {r : Reader (Option α)} {c : Cursor (Option α)} (h : fits r c) (n : ℕ) :
    fits (retry r n) (KalaiBinaryClassCursor.retry c n) := by
  induction n with
  | zero=>exact pure_fits none
  | succ n ih=>
    let next : Option α→Cursor (Option α) := fun z=>z.elim (KalaiBinaryClassCursor.retry c n) (fun a=>pureValue (some a))
    have eq : KalaiBinaryClassCursor.retry c (n+1)=chain c next := by
      funext w;cases hc : c w with
      | mk z rest=>cases z <;> simp [KalaiBinaryClassCursor.retry,chain,next,hc,pureValue]
    rw [eq];apply bind_fits r c h
    intro z;cases z with
    | none=>exact ih
    | some a=>exact pure_fits _

theorem ranges (r : Reader (Option α)) : 0≤r.mean miss ∧ 0≤r.mean live ∧ r.mean miss+r.mean live=1 := by
  induction r with
  | done z=>cases z <;> norm_num [miss,live,mean]
  | draw l u hl hu=>
    simp only [mean]
    exact ⟨by linarith only [hl.1,hu.1],by linarith only [hl.2.1,hu.2.1],by linarith only [hl.2.2,hu.2.2]⟩

def scale (m : ℝ) (n : ℕ) := ∑j ∈ Finset.range n,m^j

theorem exact_rate (r : Reader (Option α)) (n : ℕ) (pay : Option α→ℝ) (zero : pay none=0) :
    (retry r n).mean pay=r.mean pay*scale (r.mean miss) n := by
  induction n with
  | zero=>simp [retry,mean,zero,scale]
  | succ n ih=>
    rw [retry,mean_bind]
    have f (z : Option α) : (match z with | none=>retry r n | some a=>Reader.done (some a)).mean pay =
        pay z + miss z*(retry r n).mean pay := by cases z <;> simp [zero,miss,mean]
    simp_rw [f];rw [mean_add,mean_mul,ih]
    unfold scale
    rw [Finset.sum_range_succ',pow_zero]
    simp_rw [pow_succ]
    rw [←Finset.sum_mul];ring

theorem complement (m : ℝ) (n : ℕ) : (1-m)*scale m n=1-m^n := by
  induction n with
  | zero=>simp [scale]
  | succ n ih=>
    simp only [scale,Finset.sum_range_succ] at *
    rw [mul_add,ih,pow_succ];ring

/-- P is the ideal atom mass, S is the number of eligible atoms, L and U
are the common lower and upper ratios, and e bounds exhaustion. -/
theorem normalize {a b L U P S e : ℝ} {n : ℕ} (posL : 0<L) (posU : 0<U) (posS : 0<S)
    (ab : L*P≤a ∧ a≤U*P) (rate : L*S*P≤1-b ∧ 1-b≤U*S*P)
    (nn : 0≤b) (tail : b^n≤e) :
    (1-e)*L/(U*S)≤a*scale b n ∧ a*scale b n≤U/(L*S) := by
  let G:=scale b n
  have gn : 0≤G := Finset.sum_nonneg (fun j _=>pow_nonneg nn j)
  have success := complement b n
  change (1-b)*G=1-b^n at success
  have low:=mul_le_mul_of_nonneg_right rate.1 gn
  have high:=mul_le_mul_of_nonneg_right rate.2 gn
  have mx : (1-b)*G≤1 := success.trans_le (sub_le_self _ (pow_nonneg nn _))
  have mn : 1-e≤(1-b)*G := (sub_le_sub_left tail _).trans_eq success.symm
  constructor
  · apply (div_le_iff₀ (mul_pos posU posS)).mpr
    calc (1-e)*L ≤ (U*S*P*G)*L := mul_le_mul_of_nonneg_right (mn.trans high) posL.le
         _ = (L*P*G)*(U*S) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ab.1 gn) (mul_nonneg posU.le posS.le)
  · apply (le_div_iff₀ (mul_pos posL posS)).mpr
    calc (a*G)*(L*S) ≤ ((U*P)*G)*(L*S) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ab.2 gn) (mul_nonneg posL.le posS.le)
         _ = (L*S*P*G)*U := by ring
         _ ≤ 1*U := mul_le_mul_of_nonneg_right (low.trans mx) posU.le
         _ = U := one_mul _

/-- A deterministic retry cap is large enough once the one-call success
times the cap exceeds the requested number of bits of accuracy. -/
theorem tail {m : ℝ} (n k : ℕ) (nn : 0≤m) (budget : (k:ℝ)≤(n:ℝ)*(1-m)) :
    m^n≤(1/2:ℝ)^k := by
  have h:=Real.one_sub_le_exp_neg (1-m)
  rw [sub_sub_cancel] at h
  have e2 : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  calc
    m^n ≤ Real.exp (-(1-m))^n := pow_le_pow_left₀ nn h _
    _ = Real.exp ((n:ℝ)*(-(1-m))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-((k:ℝ)*1)) := Real.exp_le_exp.mpr (by linarith only [budget])
    _ = (Real.exp 1)⁻¹^k := by rw [Real.exp_neg,Real.exp_nat_mul,inv_pow]
    _ ≤ _ := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le) (by rw [one_div];exact inv_anti₀ (by norm_num) e2) _

end FairFiniteRetry
set_option linter.hashCommand false in
#print axioms FairFiniteRetry.normalize
