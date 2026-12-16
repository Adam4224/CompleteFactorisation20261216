module

public import DyadicCoefficientDraw

@[expose] public section

/-! Astra 6.2. A proposal and its acceptance coin are two independent
uniform binary words. Iterating their finite averages realizes the
coefficient experiment used in the probability bounds. -/
namespace DyadicSearchTape
open Finset DyadicCoefficientDraw FiniteGaussianCost
open scoped BigOperators
def coinSize (j : ℕ) := 2^(bits j)
def value (σ j i : ℕ) : ℤ := (i:ℤ)-(radius σ j:ℤ)
def pick (σ j i b : ℕ) : Option ℤ :=
  if i<2*radius σ j+1 ∧ b<coins σ j (value σ j i) then some (value σ j i) else none

private theorem validValue {σ j i : ℕ} (hi : i<2*radius σ j+1) :
    value σ j i∈points σ j := by
  apply mem_Icc.mpr
  unfold value
  omega

private theorem coinCap {σ j : ℕ} (hp : 0<σ) {a : ℤ} (ha : a∈points σ j) :
    coins σ j a ≤ coinSize j := by
  have up := (sub_nonneg.mp (weights hp ha).2.1).trans
    (show GaussianFibres.gaussian σ a≤1 from Real.exp_le_one_iff.mpr
      (by nlinarith only [mul_nonneg Real.pi_pos.le (sq_nonneg ((a:ℝ)/σ))]))
  have hu : weight σ j a≤1 := by exact_mod_cast up
  change (coins σ j a:ℚ)/(2:ℚ)^(bits j)≤1 at hu
  have u := (div_le_one (by positivity : (0:ℚ)<2^(bits j))).mp hu
  exact_mod_cast u

private theorem indexSum (σ j : ℕ) (f : ℤ→ℝ) :
    (∑i∈range (2*radius σ j+1),f (value σ j i))=∑a∈points σ j,f a := by
  apply sum_bij' (fun i _ => value σ j i) (fun a _ => (a+(radius σ j:ℤ)).toNat)
  · intro i hi; exact validValue (mem_range.mp hi)
  · intro a ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp ha
    apply mem_range.mpr
    have cast := Int.toNat_of_nonneg (by omega : 0≤a+(radius σ j:ℤ))
    omega
  · intro i _hi
    simp [value]
  · intro a ha
    obtain ⟨lo,_hi⟩ := mem_Icc.mp ha
    unfold value
    rw [Int.toNat_of_nonneg (by omega : 0≤a+(radius σ j:ℤ))]; omega
  · intros; rfl

private theorem initialSum (n m : ℕ) (hm : m≤n) (f : ℕ→ℝ) :
    (∑i∈range n,if i<m then f i else 0)=∑i∈range m,f i := by
  rw [←sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

noncomputable def wordMean (p b : ℕ) (f : ℕ→ℕ→ℝ) :=
  (∑i∈range p,∑k∈range b,f i k)/((p:ℝ)*b)

private theorem hits {σ j : ℕ} (hp : 0<σ) (f : ℤ→ℝ) :
    wordMean (proposalSize σ j) (coinSize j)
      (fun i k => ((pick σ j i k).map f).getD 0)=
    (∑a∈points σ j,(weight σ j a:ℝ)*f a)/(proposalSize σ j:ℝ) := by
  let D := 2*radius σ j+1
  have dp : D≤proposalSize σ j := Nat.lt_size_self (2*radius σ j)
  have one (i : ℕ) :
      (∑k∈range (coinSize j),((pick σ j i k).map f).getD 0)=
        if i<D then (coins σ j (value σ j i):ℝ)*f (value σ j i) else 0 := by
    by_cases hi : i<D
    · rw [if_pos hi]
      simp only [pick,show i<2*radius σ j+1 from hi,true_and]
      have rewrite (k : ℕ) : ((if k<coins σ j (value σ j i) then some (value σ j i) else none).map f).getD 0=
          if k<coins σ j (value σ j i) then f (value σ j i) else 0 := by split <;> rfl
      rw [sum_congr rfl (fun k _ => rewrite k),initialSum _ _ (coinCap hp (validValue hi))]
      simp
    · simp [pick,show ¬i<2*radius σ j+1 from hi,hi]
  unfold wordMean
  simp_rw [one]
  rw [initialSum _ _ dp]
  change (∑i∈range (2*radius σ j+1),(coins σ j (value σ j i):ℝ)*f (value σ j i))/_=_
  rw [indexSum σ j (fun a => (coins σ j a:ℝ)*f a)]
  have term (a : ℤ) : (weight σ j a:ℝ)*f a=(coins σ j a:ℝ)*f a/(coinSize j:ℝ) := by
    unfold weight coinSize;push_cast;ring
  simp_rw [term]
  rw [←Finset.sum_div]
  ring

noncomputable def repeatMean (σ j : ℕ) : ℕ→(Option ℤ→ℝ)→ℝ
  | 0,f => f none
  | k+1,f => wordMean (proposalSize σ j) (coinSize j)
      (fun i b => match pick σ j i b with
        | some a => f (some a)
        | none => repeatMean σ j k f)

private theorem addConst (p b : ℕ) (pp : 0<p) (bp : 0<b) (f : ℕ→ℕ→ℝ) (c : ℝ) :
    wordMean p b (fun i k => f i k+c)=wordMean p b f+c := by
  unfold wordMean
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  have P : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr pp.ne'
  have B : (b:ℝ)≠0 := Nat.cast_ne_zero.mpr bp.ne'
  field_simp

theorem cappedLaw {σ j : ℕ} (hp : 0<σ) (k : ℕ) (f : Option ℤ→ℝ) :
    repeatMean σ j k f=SamplerTransfer.draw (points σ j) (fun a => (weight σ j a:ℝ))
      (proposalSize σ j) k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let c := repeatMean σ j k f
    let g := fun a => f (some a)-c
    have eq (i b : ℕ) : (match pick σ j i b with
        | some a => f (some a) | none => c)=((pick σ j i b).map g).getD 0+c := by
      cases pick σ j i b <;> simp [g]
    change wordMean _ _ (fun i b => match pick σ j i b with | some a => f (some a) | none => c)=_
    simp_rw [eq]
    rw [addConst _ _ (by unfold proposalSize; positivity) (by unfold coinSize; positivity),hits hp]
    change (∑a∈points σ j,(weight σ j a:ℝ)*(f (some a)-c)) / _ + c =
      _ + (1-_) * SamplerTransfer.draw _ _ _ k f
    rw [←ih]
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    change (_-_ * c)/_+c=(_/_)+(1-_/_) * c
    ring

theorem vectorLaw {σ j : ℕ} (hp : 0<σ) (d : ℕ) :
    SamplerTransfer.vector (repeatMean σ j (j^24)) d = tape σ j d := by
  exact congrArg (fun P => SamplerTransfer.vector P d) (funext (cappedLaw (j:=j) hp (j^24)))
end DyadicSearchTape
#print axioms DyadicSearchTape.cappedLaw
#print axioms DyadicSearchTape.vectorLaw
