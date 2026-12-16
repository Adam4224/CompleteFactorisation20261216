module

public import RoundedPrimePhases
public import PrimeTupleProducts

@[expose] public section

/-! Astra 6.2. The positive interval count in the cyclic group certifies
a genuine interval for the integer product. All rounding errors accumulate
on the integer line before reducing modulo the period. -/
noncomputable section
namespace RoundedProductSupport
open Finset CyclicPrimeWindow PrimeFrequencyWeights RoundedPrimePhases PrimeTupleProducts
open scoped BigOperators Classical

theorem blockSupport {M : ℕ+} {m : ℕ} (n : G M) (hit : 0<tent (block M m) n) :
    ∃z : ℤ, |z|<(m:ℤ) ∧ (z:G M)=n := by
  obtain ⟨a,ha,b,hb,h⟩ := supported _ _ hit
  obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
  obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
  refine ⟨(b':ℤ)-a',?_,?_⟩
  · rw [abs_lt]
    have aa := mem_range.mp ha'
    have bb := mem_range.mp hb'
    omega
  · push_cast;exact h.symm

theorem noWrap {M : ℕ+} (s z : ℤ) (same : (s:G M)=(z:G M)) (small : |s|+|z|<(M:ℤ)) : s=z := by
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub s z (M:ℕ)).mp same
  have h := Int.eq_zero_of_abs_lt_dvd d
    ((abs_sub z s).trans_lt ((add_comm |z| |s|) ▸ small))
  omega

theorem sumErrors {k : ℕ} {δ w : ℝ} (dp : 0<δ) (t : Fin k→ℝ) (bound : ∀i, |t i|≤w) :
    let n := ∑i,rounded δ (t i)
    |δ*(n:ℝ)|≤(k:ℝ)*(w+δ) ∧ |(∑i,t i)-δ*(n:ℝ)|≤(k:ℝ)*δ := by
  intro n
  have per (i) := rounding dp (t i)
  have coords (i) : |δ*(rounded δ (t i):ℝ)|≤w+δ := by
    rw [abs_le]
    rcases abs_le.mp (bound i) with ⟨a,b⟩
    exact ⟨by linarith only [a,(per i).2],by linarith only [b,(per i).1,dp]⟩
  have pos (i) : |t i-δ*(rounded δ (t i):ℝ)|≤δ := by
    rw [abs_of_nonneg (per i).1];exact (per i).2.le
  have eq : δ*(n:ℝ)=∑i,δ*(rounded δ (t i):ℝ) := by dsimp only [n];push_cast;rw [mul_sum]
  rw [eq,←sum_sub_distrib]
  constructor
  · apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => coords i)
  · apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => pos i)

theorem logWindow {M : ℕ+} {m k : ℕ} {δ w r : ℝ} (dp : 0<δ) (t : Fin k→ℝ)
    (size : ∀i,|t i|≤w) (room : (k:ℝ)*(w+δ)+(m:ℝ)*δ≤(M:ℕ)*δ) (width : ((m:ℝ)+k)*δ≤r)
    (hit : 0<tent (block M m) (∑i,(rounded δ (t i):G M))) : |∑i,t i|≤r := by
  let n := ∑i,rounded δ (t i)
  obtain ⟨z,zp,zh⟩ := blockSupport _ hit
  have eq : (n:G M)=(z:G M) := by rw [zh];simp [n]
  obtain ⟨sz,gap⟩ := sumErrors dp t size
  change |δ*(n:ℝ)|≤_ at sz
  change |(∑i,t i)-δ*(n:ℝ)|≤_ at gap
  have sp : (|z|:ℝ)<(m:ℝ) := by exact_mod_cast zp
  have small : |n|+|z|<((M:ℕ):ℤ) := by
    have scalar := mul_lt_mul_of_pos_left sp dp
    rw [abs_mul,abs_of_pos dp] at sz
    have t' : δ*(|(n:ℝ)|+|(z:ℝ)|)<δ*(M:ℕ) := by nlinarith only [sz,scalar,room]
    have := (mul_lt_mul_iff_right₀ dp).mp t'
    exact_mod_cast this
  have same := noWrap n z eq small
  have zle : |δ*(n:ℝ)|≤δ*(m:ℝ) := by rw [same,abs_mul,abs_of_pos dp];exact mul_le_mul_of_nonneg_left sp.le dp.le
  have shift := abs_add_le ((∑i,t i)-δ*(n:ℝ)) (δ*(n:ℝ))
  rw [sub_add_cancel] at shift
  nlinarith only [shift,gap,zle,width]

theorem physical {M : ℕ+} {S : Finset ℕ} {m k : ℕ} {δ w r b X : ℝ} (dp : 0<δ)
    (xp : 0<X) (center : (k:ℝ)*b=Real.log X) (prime : ∀p∈S,Nat.Prime p)
    (size : ∀p∈S,|Real.log p-b|≤w) (room : (k:ℝ)*(w+δ)+(m:ℝ)*δ≤(M:ℕ)*δ)
    (width : ((m:ℝ)+k)*δ≤r) (v : T S k)
    (hit : 0<tent (block M m) (∑i,(rounded δ (Real.log (v i:ℕ)-b):G M))) :
    X*Real.exp (-r)≤value S v ∧ (value S v:ℝ)≤X*Real.exp r := by
  have l := logWindow dp (fun i => Real.log (v i:ℕ)-b) (fun i => size (v i) (v i).property) room width hit
  have pn (i) : (0:ℝ)<(v i:ℕ) := Nat.cast_pos.mpr (prime _ (v i).property).pos
  have vv : (0:ℝ)<(value S v:ℕ) := by unfold value;push_cast;exact prod_pos (fun i _ => pn i)
  have lv : Real.log (value S v:ℕ)=∑i,Real.log (v i:ℕ) := by
    unfold value;push_cast;rw [Real.log_prod fun i _ => (pn i).ne']
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←lv,center] at l
  rw [abs_le] at l
  constructor
  · rw [←Real.exp_log xp,←Real.exp_add,←Real.exp_log vv,Real.exp_le_exp]
    linarith only [l.1]
  · rw [←Real.exp_log xp,←Real.exp_add,←Real.exp_log vv,Real.exp_le_exp]
    linarith only [l.2]

end RoundedProductSupport
#print axioms RoundedProductSupport.physical
