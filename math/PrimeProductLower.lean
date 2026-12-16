module

public import PrimeCharacteristic

@[expose] public section

/-! Astra 6.2. Finite prime-product lower bound for the very same prime
set in the twisted von Mangoldt estimate and the odd-smooth interval count. -/
noncomputable section
namespace PrimeProductLower
open Finset Complex PrimePowerRemoval PrimeCharacteristic PrimeLogTransform PrimeIntervalCount
open CyclicPrimeWindow PrimeFrequencyWeights RoundedPrimePhases PrimeTupleProducts PrimeIntervalSupply
open scoped BigOperators Classical

theorem windowData (y : ℕ) {b w W : ℝ} (wp : 0<w) (wz : 0≤W)
    (minPrime : 2≤Real.exp (b-w)) (maximum : Real.exp (b+w)<(y:ℝ)+1) (T : ℝ) :
    let a := ⌊Real.exp (b-w)⌋₊
    let c := ⌊Real.exp (b+w)⌋₊
    let W' := W+(Nat.log 2 c:ℕ)*Real.log c
    let e := (4*W'*PrimeAbel.recip a+3/(a:ℝ))/(2*w)
    let S := primes a c
    (∀ξ : ℝ,|ξ|≤T → ∀n∈Icc a c,‖partialSum (mangoldt ξ) n-main ξ n‖≤W*Real.sqrt n) →
    (∀p∈S,Nat.Prime p) ∧ (∀p∈S,p≤y) ∧ (∀p∈S,Odd p) ∧ 0≤b+w ∧
    (∀p∈S,|Real.log p-b|≤w) ∧ (∀p:S,0≤logWeight w p) ∧ 0≤e ∧
    (∀ξ : ℝ, |ξ|≤T → ‖(∑p:S,(logWeight w p:ℂ)*wave (ξ*(Real.log (p:ℕ)-b)))-(sinc (w*ξ):ℂ)‖≤e) := by
  intro a c W' e S source
  have px := Real.exp_pos (b-w)
  have py := Real.exp_pos (b+w)
  have ap : 2≤a := (Nat.le_floor_iff px.le).mpr (by exact_mod_cast minPrime)
  have Sinfo {p} (hp : p∈S) : (a<p ∧ p≤c) ∧ Nat.Prime p := by
    exact ⟨mem_Ioc.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have pr := fun p (h : p∈S) => (Sinfo h).2
  have bw : 0≤b+w := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_zero];exact (by norm_num : (1:ℝ)≤2).trans (minPrime.trans (Real.exp_le_exp.mpr (by linarith)))
  have small (p) (hp : p∈S) : p≤y := by
    have a₁ : (p:ℝ)≤(c:ℝ) := Nat.cast_le.mpr (Sinfo hp).1.2
    have := (a₁.trans (Nat.floor_le py.le)).trans_lt maximum
    have hn : p<y+1 := by exact_mod_cast (show (p:ℝ)<((y+1:ℕ):ℝ) by push_cast;assumption)
    exact Nat.le_of_lt_succ hn
  have odd (p) (hp : p∈S) : Odd p := (Nat.Prime.odd_of_ne_two (pr p hp) (by have := (Sinfo hp).1.1;omega))
  have size (p) (hp : p∈S) : |Real.log p-b|≤w := by
    have low : Real.exp (b-w)<(p:ℝ) := (Nat.lt_floor_add_one _).trans_le
      (by exact_mod_cast Nat.succ_le_of_lt (Sinfo hp).1.1)
    have hi : (p:ℝ)≤Real.exp (b+w) := (Nat.cast_le.mpr (Sinfo hp).1.2).trans (Nat.floor_le py.le)
    have lo := Real.log_lt_log px low
    have up := Real.log_le_log (Nat.cast_pos.mpr (pr p hp).pos) hi
    rw [Real.log_exp] at lo up
    rw [abs_le];constructor <;> linarith
  have nonneg (p : S) : 0≤logWeight w p := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (pr p p.property).one_lt.le)) (by positivity)
  have ez : 0≤e := by
    have cz : 0<c := by
      have ac : a≤c := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
      omega
    have pW : 0≤W' := add_nonneg wz (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast cz)))
    exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) pW) (by unfold PrimeAbel.recip;positivity)) (by positivity)) (by positivity)
  refine ⟨pr,small,odd,bw,size,nonneg,ez,?_⟩
  intro ξ bound
  exact characteristic ξ b w wp W wz (by omega) (source ξ bound)

theorem lower (M : ℕ+) (m k l u y : ℕ) {X r b w L W : ℝ} (xp : 0<X) (wp : 0<w)
    (lp : 0<L) (wz : 0≤W) (center : (k:ℝ)*b=Real.log X) (even : Even k)
    (mp : 0<m) (mM : m≤(M:ℕ)) (lpos : 0<l) (lu : l≤u)
    (minPrime : 2≤Real.exp (b-w)) (maximum : Real.exp (b+w)<(y:ℝ)+1) :
    let a := ⌊Real.exp (b-w)⌋₊
    let c := ⌊Real.exp (b+w)⌋₊
    let W' := W+(Nat.log 2 c:ℕ)*Real.log c
    let e := (4*W'*PrimeAbel.recip a+3/(a:ℝ))/(2*w)
    let δ := stride M L
    let scale := fun h : ℕ => 2*Real.pi*(h:ℝ)/L
    let E := e+scale u*δ*(1+e)
    (∀ξ : ℝ,|ξ|≤scale u → ∀n∈Icc a c,‖partialSum (mangoldt ξ) n-main ξ n‖≤W*Real.sqrt n) →
    (k:ℝ)*(w+δ)+(m:ℝ)*δ≤(M:ℕ)*δ → ((m:ℝ)+k)*δ≤r →
    ((2*l+1:ℕ):ℝ)*((m:ℝ)/(M:ℕ))*((k:ℝ)*E*(1+E)^(k-1))+(1/(w*scale l)+E)^k+
       (1+e)^k*((M:ℕ)/(2*(m:ℝ)*u))≤((m:ℝ)/(M:ℕ))/2 →
    ((m:ℝ)/(M:ℕ))/2*(X*Real.exp (-r))≤(integers y X r).card*(k.factorial:ℝ)*((b+w)/(2*w))^k := by
  intro a c W' e δ scale E source room width budget
  obtain ⟨pr,small,odd,bw,size,nonneg,ez,est⟩ := windowData y wp wz minPrime maximum (scale u) source
  have δp : 0<δ := div_pos lp (Nat.cast_pos.mpr M.pos)
  apply count pr small odd xp wp bw δp center size room width
  apply realMass M m k l u mp mM even (lpos.trans_le lu) lu (logWeight w) _ nonneg lp wp ez lpos _ budget
  exact est

end PrimeProductLower
#print axioms PrimeProductLower.lower
