module

public import FifthOwnRationalPopulation
public import Mathlib.Algebra.BigOperators.Module

@[expose] public section

/-! Astra 6.2. The native sampling prime interval, with its exact
integer endpoints, and transfer from its Chebyshev prefix estimate. -/
noncomputable section
namespace SamplingPrimeThetaMoment
open Filter Finset Real FifthIncoming FifthOwnRationalPopulation
open scoped Topology BigOperators Classical

def low (M : ℕ) := 3*M/4

def value (M p : ℕ) : ℝ := (M:ℝ)/((p:ℝ)-1)

def moment (M j : ℕ) : ℝ := (∑ p∈fieldPrimes M,(value M p)^j)/(fieldPrimes M).card

def density (M j : ℕ) : ℝ := (∑ p∈fieldPrimes M,log (p:ℝ)*(value M p)^j)/(M:ℝ)

def reference (M j : ℕ) : ℝ := (∑ p∈Ioc (low M) M,(value M p)^j)/(M:ℝ)

theorem under (M : ℕ) : low M≤M := by unfold low; omega

theorem floorError (M : ℕ) : (0:ℝ)≤(3/4:ℝ)*M-low M ∧ (3/4:ℝ)*M-low M≤1 := by
  have a : (4:ℝ)*(low M:ℝ)≤3*M := by exact_mod_cast (show 4*low M≤3*M by unfold low; omega)
  have b : (3:ℝ)*M≤4*(low M:ℝ)+4 := by exact_mod_cast (show 3*M≤4*low M+4 by unfold low; omega)
  constructor <;> linarith

theorem lowest (M : ℕ) (big : 8≤M) : (M:ℝ)/2≤low M := by
  have e := (floorError M).2
  have h : (8:ℝ)≤M := by exact_mod_cast big
  linarith

theorem limitLow : Tendsto (fun M : ℕ=>(low M:ℝ)/M) atTop (𝓝 (3/4)) := by
  have inv : Tendsto (fun M : ℕ=>(M:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have diff : Tendsto (fun M : ℕ=>(low M:ℝ)/M-3/4) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ inv
    filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
    have z : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
    have e := floorError M
    have h : (low M:ℝ)/M-3/4≤0 := sub_nonpos.mpr ((div_le_iff₀ z).mpr (by linarith only [e.1]))
    rw [Real.norm_eq_abs,abs_of_nonpos h,neg_sub,←one_div (M:ℝ),
      le_div_iff₀ z,sub_mul,div_mul_cancel₀ _ z.ne']
    linarith only [e.2]
  convert diff.add (tendsto_const_nhds (x:=3/4)) using 1 <;> simp

theorem abelBound {n : ℕ} (hn : 0<n) (w g : ℕ→ℝ) (E : ℝ)
    (wn : 0≤w (n-1)) (hm : ∀ i<n-1,w (i+1)≤w i)
    (err : ∀ t≤n, |∑ i∈range t,g i|≤E) :
    |∑ i∈range n,w i*g i|≤w 0*E := by
  have formula := Finset.sum_range_by_parts w g n
  simp only [smul_eq_mul] at formula
  rw [formula]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg wn]
  have lastBound := mul_le_mul_of_nonneg_left (err n le_rfl) wn
  have bits : |∑ i∈range (n-1),(w (i+1)-w i)*∑ j∈range (i+1),g j|≤
      ∑ i∈range (n-1),(w i-w (i+1))*E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    have h := hm i (mem_range.mp hi)
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact mul_le_mul_of_nonneg_left (err _ (by have := mem_range.mp hi; omega)) (sub_nonneg.mpr h)
  rw [←sum_mul,show (∑i∈range (n-1), (w i-w (i+1)))=w 0-w (n-1) by
    exact Finset.sum_range_sub' w (n-1)] at bits
  linarith only [lastBound,bits]

def err (p : ℕ) : ℝ := (if p.Prime then log (p:ℝ) else 0)-1

theorem sumOffset (a t : ℕ) (f : ℕ→ℝ) :
    (∑ i∈range t,f (a+1+i))=∑ p∈Ioc a (a+t),f p := by
  rw [show Ioc a (a+t)=Ico (a+1) (a+t+1) by ext p; simp,Finset.sum_Ico_eq_sum_range]
  rw [show a+t+1-(a+1)=t by omega]

theorem primePrefix (rh : RiemannHypothesis) {M a t : ℕ} (a0 : 0<a) (ta : a+t≤M) :
    |∑ i∈range t,err (a+1+i)|≤2*primePrice M := by
  rw [sumOffset,show (∑ p∈Ioc a (a+t),err p)=theta (primes a (a+t))-(t:ℝ) by
    simp only [err,sum_sub_distrib,theta,primes,sum_filter,sum_const,nsmul_eq_mul,mul_one,
      Nat.card_Ioc,Nat.add_sub_cancel_left]]
  have h := thetaBand rh a0 (show a≤a+t by omega) ta
  simpa only [Nat.cast_add,add_sub_cancel_left] using h

theorem transfer (rh : RiemannHypothesis) (j : ℕ) (j2 : j≤2) :
    ∀ᶠ M : ℕ in atTop,|density M j-reference M j|≤8*(M:ℝ)^(-1/4:ℝ) := by
  filter_upwards [primePriceSmall,eventually_ge_atTop (8:ℕ)] with M pm big
  let a := low M
  let n := M-a
  let w := fun i : ℕ=>(value M (a+1+i))^j
  have an : a<M := by change low M<M; unfold low; omega
  have hn : 0<n := by change 0<M-a; omega
  have ah : (M:ℝ)/2≤a := lowest M big
  have M0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have a0 : (0:ℝ)<a := (half_pos M0).trans_le ah
  have wa (i : ℕ) : w i=((M:ℝ)/((a:ℝ)+i))^j := by simp [w,value,Nat.cast_add]; ring_nf
  have pos : 0≤w (n-1) := by rw [wa]; positivity
  have decreasing (i : ℕ) (_hi : i<n-1) : w (i+1)≤w i := by
    rw [wa,wa]
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_left M0.le (by positivity)
    exact add_le_add_right (by exact_mod_cast Nat.le_succ i) _
  have pf (t : ℕ) (ht : t≤n) : |∑ i∈range t,err (a+1+i)|≤2*(M:ℝ)^(3/4:ℝ) :=
    (primePrefix rh (M:=M) (Nat.cast_pos.mp a0) (by change t≤M-a at ht; omega)).trans (by linarith only [pm])
  have bound := abelBound hn w (fun i=>err (a+1+i)) _ pos decreasing pf
  have start : w 0≤4 := by
    rw [wa,Nat.cast_zero,add_zero]
    have R : (M:ℝ)/a≤2 := (div_le_iff₀ a0).mpr (by linarith only [ah])
    have pow := pow_le_pow_left₀ (show 0≤(M:ℝ)/a by positivity) R (n:=j)
    exact pow.trans (by interval_cases j <;> norm_num)
  have weight := bound.trans (mul_le_mul_of_nonneg_right start (by positivity))
  have eq : (∑ i∈range n,w i*err (a+1+i))=
      (∑ p∈fieldPrimes M,log (p:ℝ)*(value M p)^j)-∑ p∈Ioc a M,(value M p)^j := by
    change (∑ i∈range n,(fun p=>(value M p)^j*err p) (a+1+i))=_
    rw [sumOffset a n (fun p=>(value M p)^j*err p),show a+n=M by change a+(M-a)=M; omega]
    simp only [err,mul_sub,mul_one,sum_sub_distrib,fieldPrimes,low,sum_filter]
    congr 1
    apply sum_congr (by rfl)
    intro p _
    by_cases h : p.Prime <;> simp [h,mul_comm]
  unfold density reference
  rw [←sub_div,abs_div,abs_of_nonneg M0.le,←eq]
  refine (div_le_div_of_nonneg_right weight M0.le).trans_eq ?_
  rw [show (4:ℝ)*(2*(M:ℝ)^(3/4:ℝ))=8*(M:ℝ)^(3/4:ℝ) by ring,mul_div_assoc]
  congr 1
  rw [show (-1/4:ℝ)=3/4-1 by norm_num,Real.rpow_sub M0,Real.rpow_one]

end SamplingPrimeThetaMoment
#print axioms SamplingPrimeThetaMoment.transfer
