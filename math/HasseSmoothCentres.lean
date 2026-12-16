module

public import HasseCentreFibres

@[expose] public section

/-! Astra 6.2. Transfer from translated product counts to the actual
odd smooth integers in the open Hasse interval about each integer centre. -/
noncomputable section
namespace HasseSmoothCentres
open Finset CyclicPrimeWindow HasseOffsetEnergy
open PrimeIntervalCount PrimeTupleProducts PrimeFrequencyWeights RoundedPrimePhases
open scoped Classical BigOperators

def orders (y p : ℕ) : Finset ℕ :=
  (range ⌈(p:ℝ)+Real.sqrt p⌉₊).filter (fun n : ℕ =>
    (p:ℝ)-Real.sqrt p<(n:ℝ) ∧ Odd n ∧ SmoothIntervals.smooth y n)

theorem memOrders {y p n : ℕ} : n∈orders y p ↔
    (p:ℝ)-Real.sqrt p<(n:ℝ) ∧ (n:ℝ)<(p:ℝ)+Real.sqrt p ∧ Odd n ∧ SmoothIntervals.smooth y n := by
  simp only [orders,mem_filter,mem_range,Nat.lt_ceil];tauto

theorem inside {X x : ℝ} {p : ℕ} (x₁ : 1≤X) (pl : X≤(p:ℝ)) (pu : (p:ℝ)≤2*X)
    (xl : (p:ℝ)≤x) (xu : x<(p:ℝ)+1/2) :
    let r := 1/(16*Real.sqrt X)
    X/2≤x*Real.exp (-r) ∧ (p:ℝ)-Real.sqrt p<x*Real.exp (-r) ∧ x*Real.exp r<(p:ℝ)+Real.sqrt p := by
  intro r
  have xp : 0<X := by linarith only [x₁]
  have s := Real.sq_sqrt xp.le
  have sx : 1≤Real.sqrt X := (Real.le_sqrt (by norm_num) xp.le).mpr (by simpa using x₁)
  have px : 0≤x := le_trans xp.le (pl.trans xl)
  have rp : 0≤r := by dsimp only [r];positivity
  have rs : r≤1/2 := by dsimp only [r];rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)];linarith only [sx]
  have de := Real.abs_exp_sub_one_le (show |r|≤1 by rw [abs_of_nonneg rp];linarith only [rs])
  rw [abs_of_nonneg rp] at de
  have up := mul_le_mul_of_nonneg_left (abs_le.mp de).2 px
  have dn := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg r) px
  have size : 2*r*x≤5*Real.sqrt X/16 := by
    dsimp only [r]
    rw [show 2*(1/(16*Real.sqrt X))*x=(2*x)/(16*Real.sqrt X) by ring,div_le_iff₀ (by positivity)]
    nlinarith only [s,xu,pu,x₁]
  have ord := Real.sqrt_le_sqrt pl
  have half := mul_le_mul_of_nonneg_left (show 1/2≤1-r by linarith only [rs]) px
  constructor
  · nlinarith only [dn,half,pl,xl]
  constructor
  · nlinarith only [dn,size,ord,sx,xl,mul_nonneg rp px]
  · nlinarith only [up,size,ord,sx,xu]

theorem supply {X δ w b : ℝ} {p y m k : ℕ} {S : Finset ℕ} {M : ℕ+}
    (x₁ : 1≤X) (dp : 0<δ) (pl : X≤(p:ℝ)) (pu : (p:ℝ)≤2*X) {a : ℕ} (mem : a∈HasseCentreFibres.indices X δ p)
    (prime : ∀v∈S,Nat.Prime v) (small : ∀v∈S,v≤y) (odd : ∀v∈S,Odd v)
    (wp : 0<w) (bw : 0≤b+w) (center : (k:ℝ)*b=Real.log X) (size : ∀v∈S,|Real.log v-b|≤w)
    (room : (k:ℝ)*(w+δ)+1+(m:ℝ)*δ≤(M:ℕ)*δ) (width : ((m:ℝ)+k)*δ≤1/(16*Real.sqrt X)) :
    let n := fun v : S => (rounded δ (Real.log (v:ℕ)-b):G M)
    let h := (m:ℝ)/(M:ℕ)
    h/2≤shifted (block M m) (logWeight w) n k (a:G M) →
    h*X/4≤((orders y p).card:ℝ)*(k.factorial:ℝ)*((b+w)/(2*w))^k := by
  intro n h good
  have xp : 0<X := by linarith only [x₁]
  let r := 1/(16*Real.sqrt X)
  let x := X*Real.exp (δ*a)
  obtain ⟨xl,xu⟩ := (HasseCentreFibres.memIndices xp dp pl).mp mem
  obtain ⟨half,l,u⟩ := inside x₁ pl pu xl xu
  have ar := HasseCentreFibres.range x₁ dp pl pu mem
  have rm : (k:ℝ)*(w+δ)+|δ*((a:ℤ):ℝ)|+(m:ℝ)*δ≤(M:ℕ)*δ := by push_cast;linarith only [ar,room]
  have realz : 0<x := mul_pos xp (Real.exp_pos _)
  have sub : integers y x r⊆orders y p := by
    intro j hj
    obtain ⟨jl,ju,jo,js⟩ := (mem_iff realz).mp hj
    exact memOrders.mpr ⟨l.trans_le jl,ju.trans_lt u,jo,js⟩
  have num := HasseOffsetSupport.distinct (M:=M) (m:=m) (a:ℤ) prime small odd xp wp bw dp center size rm width
  push_cast at num
  have lower := num good
  have hz : 0≤h/2 := by dsimp only [h];positivity
  have z := mul_le_mul_of_nonneg_left half hz
  have pc : 0≤(b+w)/(2*w) := div_nonneg bw (by positivity)
  have top := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card sub) : ((integers y x r).card:ℝ)≤_) (Nat.cast_nonneg k.factorial)) (pow_nonneg pc k)
  exact (show h*X/4=h/2*(X/2) by ring).le.trans (z.trans (lower.trans top))

end HasseSmoothCentres
#print axioms HasseSmoothCentres.inside
#print axioms HasseSmoothCentres.supply
