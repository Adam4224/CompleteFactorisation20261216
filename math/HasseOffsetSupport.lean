module

public import HasseOffsetEnergy
public import PrimeIntervalCount

@[expose] public section

/-! Astra 6.2. A nonzero translated cyclic test places the genuine prime
product in the Hasse-scale interval about its physical grid centre. -/
noncomputable section
namespace HasseOffsetSupport
open Finset CyclicPrimeWindow PrimeFrequencyWeights RoundedPrimePhases PrimeTupleProducts
open RoundedProductSupport PrimeIntervalCount HasseOffsetEnergy
open scoped BigOperators Classical

theorem logWindow {M : ℕ+} {m k : ℕ} {δ w r : ℝ} (dp : 0<δ) (a : ℤ) (t : Fin k→ℝ)
    (size : ∀i,|t i|≤w) (room : (k:ℝ)*(w+δ)+|δ*a|+(m:ℝ)*δ≤(M:ℕ)*δ)
    (width : ((m:ℝ)+k)*δ≤r)
    (hit : 0<tent (block M m) ((∑i,(rounded δ (t i):G M))-(a:G M))) : |(∑i,t i)-δ*a|≤r := by
  let n := ∑i,rounded δ (t i)
  obtain ⟨z,zp,zh⟩ := blockSupport _ hit
  have eq : ((n-a:ℤ):G M)=(z:G M) := by rw [zh];simp [n]
  obtain ⟨sz,gap⟩ := sumErrors dp t size
  change |δ*(n:ℝ)|≤_ at sz
  change |(∑i,t i)-δ*(n:ℝ)|≤_ at gap
  have q : |δ*((n-a:ℤ):ℝ)|≤(k:ℝ)*(w+δ)+|δ*a| := by
    rw [Int.cast_sub,mul_sub];exact (abs_sub _ _).trans (add_le_add_left sz _)
  have mag : (|z|:ℝ)<(m:ℝ) := by exact_mod_cast zp
  have hmag := mul_lt_mul_of_pos_left mag dp
  rw [abs_mul,abs_of_pos dp] at q
  have h : δ*(|((n-a:ℤ):ℝ)|+|(z:ℝ)|)<δ*(M:ℕ) := by nlinarith only [q,hmag,room]
  have small : |n-a|+|z|<((M:ℕ):ℤ) := by exact_mod_cast (mul_lt_mul_iff_right₀ dp).mp h
  have zz := noWrap (n-a) z eq small
  have short : |δ*((n-a:ℤ):ℝ)|≤δ*(m:ℝ) := by
    rw [zz,abs_mul,abs_of_pos dp];exact mul_le_mul_of_nonneg_left mag.le dp.le
  have sum := abs_add_le ((∑i,t i)-δ*(n:ℝ)) (δ*((n-a:ℤ):ℝ))
  rw [Int.cast_sub] at sum
  rw [show (∑i,t i)-δ*(n:ℝ)+δ*((n:ℝ)-a)=(∑i,t i)-δ*a by ring] at sum
  rw [Int.cast_sub] at short
  nlinarith only [gap,short,sum,width]

theorem physical {M : ℕ+} {S : Finset ℕ} {m k : ℕ} {δ w r b X : ℝ} (dp : 0<δ) (a : ℤ)
    (xp : 0<X) (center : (k:ℝ)*b=Real.log X) (prime : ∀p∈S,Nat.Prime p)
    (size : ∀p∈S,|Real.log p-b|≤w) (room : (k:ℝ)*(w+δ)+|δ*a|+(m:ℝ)*δ≤(M:ℕ)*δ)
    (width : ((m:ℝ)+k)*δ≤r) (v : T S k)
    (hit : 0<tent (block M m) ((∑i,(rounded δ (Real.log (v i:ℕ)-b):G M))-(a:G M))) :
    let x := X*Real.exp (δ*a)
    x*Real.exp (-r)≤value S v ∧ (value S v:ℝ)≤x*Real.exp r := by
  intro x
  have l := logWindow dp a (fun i => Real.log (v i:ℕ)-b) (fun i => size (v i) (v i).property) room width hit
  have pn (i) : (0:ℝ)<(v i:ℕ) := Nat.cast_pos.mpr (prime _ (v i).property).pos
  have vv : (0:ℝ)<(value S v:ℕ) := by unfold value;push_cast;exact prod_pos (fun i _ => pn i)
  have lv : Real.log (value S v:ℕ)=∑i,Real.log (v i:ℕ) := by
    unfold value;push_cast;rw [Real.log_prod fun i _ => (pn i).ne']
  have xpos : 0<x := mul_pos xp (Real.exp_pos _)
  have lx : Real.log x=Real.log X+δ*a := by rw [Real.log_mul xp.ne' (Real.exp_pos _).ne',Real.log_exp]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←lv,center] at l
  rw [abs_le] at l
  constructor
  · rw [←Real.exp_log xpos,←Real.exp_add,←Real.exp_log vv,Real.exp_le_exp,lx]
    linarith only [l.1]
  · rw [←Real.exp_log xpos,←Real.exp_add,←Real.exp_log vv,Real.exp_le_exp,lx]
    linarith only [l.2]

theorem distinct {S : Finset ℕ} {M : ℕ+} {y m k : ℕ} {X r b w δ : ℝ} (a : ℤ)
    (prime : ∀p∈S,Nat.Prime p) (small : ∀p∈S,p≤y) (odd : ∀p∈S,Odd p)
    (xp : 0<X) (wp : 0<w) (bw : 0≤b+w) (dp : 0<δ) (center : (k:ℝ)*b=Real.log X)
    (size : ∀p∈S,|Real.log p-b|≤w) (room : (k:ℝ)*(w+δ)+|δ*a|+(m:ℝ)*δ≤(M:ℕ)*δ)
    (width : ((m:ℝ)+k)*δ≤r) :
    let x := X*Real.exp (δ*a)
    let n := fun p : S => (rounded δ (Real.log (p:ℕ)-b):G M)
    ((m:ℝ)/(M:ℕ))/2≤shifted (block M m) (logWeight w) n k (a:G M) →
      ((m:ℝ)/(M:ℕ))/2*(x*Real.exp (-r))≤(integers y x r).card*(k.factorial:ℝ)*((b+w)/(2*w))^k := by
  intro x n lower
  have px : 0<x := mul_pos xp (Real.exp_pos _)
  let test := fun v : T S k => tent (block M m) ((∑i,n (v i))-(a:G M))
  let vals := (univ.filter (fun v => 0<test v)).image (value S)
  have nz (p : S) : 0≤logWeight w p := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (prime p p.property).one_lt.le)) (by positivity)
  have bound (p : S) : logWeight w p*(p:ℕ)≤(b+w)/(2*w) := by
    have pp : (0:ℝ)<(p:ℕ) := Nat.cast_pos.mpr (prime p p.property).pos
    rw [logWeight,div_mul_eq_div_div,div_mul_cancel₀ _ pp.ne']
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (size p p.property)).2]) (by positivity)
  have support (v : T S k) (hit : 0<test v) := physical dp a xp center prime size room width v hit
  have sub : vals⊆integers y x r := by
    intro p hp
    obtain ⟨v,h,rfl⟩ := mem_image.mp hp
    obtain ⟨lb,ub⟩ := support v (mem_filter.mp h).2
    exact (mem_iff px).mpr ⟨lb,ub,PrimeTupleProducts.odd S odd v,smooth S prime small v⟩
  have cpos : 0≤(b+w)/(2*w) := div_nonneg bw (by positivity)
  have lo := mul_pos px (Real.exp_pos (-r))
  have h := testBound S (logWeight w) k test (fun _ => tentBound _ _) prime nz cpos lo bound (fun v hit => (support v hit).1)
  change shifted (block M m) (logWeight w) n k (a:G M)≤(vals.card:ℝ)*k.factorial*(_/(x*Real.exp (-r))) at h
  rw [←mul_div_assoc] at h
  exact ((le_div_iff₀ lo).mp (lower.trans h)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card sub) (Nat.cast_nonneg k.factorial)) (pow_nonneg cpos _))

end HasseOffsetSupport
#print axioms HasseOffsetSupport.logWindow
#print axioms HasseOffsetSupport.distinct
