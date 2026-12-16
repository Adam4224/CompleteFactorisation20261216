module

public import BoundedGaussian
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! Astra 6.2. A discrete Gaussian on an arbitrarily translated arithmetic
progression. Its positive test is bounded from one physical central interval
and an exponentially small tail, uniformly in the centre. -/
namespace GaussianSlice
open Finset Real GaussianFibres
open scoped BigOperators Classical

noncomputable def pos (a h : ℝ) (i : ℤ) := a+h*i
noncomputable def weight (s h a c : ℝ) (i : ℤ) := gaussian s (pos a h i-c)
noncomputable def window (s h a c R : ℝ) : Finset ℤ :=
  Icc ⌈(c-R*s-a)/h⌉ ⌊(c+R*s-a)/h⌋
noncomputable def tail (R : ℝ) := Real.exp (-Real.pi*R^2/2)

theorem windowIff {s h a c R : ℝ} (hh : 0<h) (i : ℤ) :
    i∈window s h a c R ↔ |pos a h i-c|≤R*s := by
  rw [window,mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hh,le_div_iff₀ hh,abs_le]
  dsimp only [pos];constructor <;> rintro ⟨b,d⟩ <;> constructor <;> nlinarith only [b,d]

theorem scaleBounds {s h : ℝ} (sp : 0<s) (hp : 0<h) (a c : ℝ) (tight : thetaError (s/h)≤1/2) :
    Summable (weight s h a c) ∧ s/h/2≤∑' i,weight s h a c i ∧ (∑' i,weight s h a c i)≤2*(s/h) := by
  let m := s/h
  have mp : 0<m := div_pos sp hp
  have p := abs_le.mp (progression sp hp a c)
  change -thetaError m≤(∑' i,weight s h a c i)/m-1 ∧ (∑' i,weight s h a c i)/m-1≤thetaError m at p
  have b : (1-thetaError m)*m≤(∑' i,weight s h a c i) := (le_div_iff₀ mp).mp (by linarith only [p.1])
  have d : (∑' i,weight s h a c i)≤(1+thetaError m)*m := (div_le_iff₀ mp).mp (by linarith only [p.2])
  have bound := mul_le_mul_of_nonneg_right tight mp.le
  have first : m/2≤(∑' i,weight s h a c i) := by linarith only [b,bound]
  have last : (∑' i,weight s h a c i)≤2*m := by linarith only [d,bound,mp]
  refine ⟨?_,first,last⟩
  by_contra no
  rw [tsum_eq_zero_of_not_summable no] at first;linarith

theorem expandTail {s R x : ℝ} (sp : 0<s) (rz : 0≤R) (out : R*s < |x|) :
    gaussian s x≤tail R*gaussian (2*s) x := by
  have b : R≤|x/s| := by rw [abs_div,abs_of_pos sp];exact (le_div_iff₀ sp).mpr out.le
  have sq := pow_le_pow_left₀ rz b 2
  rw [sq_abs] at sq
  have qa : (x/(2*s))^2=(x/s)^2/4 := by ring
  unfold gaussian tail
  rw [← Real.exp_add,qa]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left sq Real.pi_pos.le,
    mul_nonneg Real.pi_pos.le (sq_nonneg (x/s))]

theorem test {s h a c R : ℝ} (sp : 0<s) (hp : 0<h) (rz : 0≤R) (tight : thetaError (s/h)≤1/2)
    (f : ℤ → ℝ) (fz : ∀i,0≤f i) (fo : ∀i,f i≤1) :
    Summable (fun i => weight s h a c i*f i) ∧
    (∑' i,weight s h a c i*f i)≤(∑ i∈window s h a c R,f i)+4*(s/h)*tail R := by
  let W := window s h a c R
  let w := weight s h a c
  let g := weight (2*s) h a c
  have ws := (scaleBounds sp hp a c tight).1
  have dbl : 0<2*s := by linarith
  have big := scaleBounds dbl hp a c
    ((thetaErrorAntitone (div_pos sp hp) (div_le_div_of_nonneg_right (show s≤2*s by linarith) hp.le)).trans tight)
  have tz : 0≤tail R := (Real.exp_pos _).le
  have sum := Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.exp_pos _).le (fz i))
    (fun i => mul_le_of_le_one_right (Real.exp_pos _).le (fo i)) ws
  refine ⟨sum,?_⟩
  have split := sum.sum_add_tsum_subtype_compl W
  let O := {i : ℤ // i∉W}
  have per (i : O) : w i.val*f i.val ≤ tail R*g i.val := by
    have off : R*s < |pos a h i.val-c| := lt_of_not_ge (fun e => i.prop ((windowIff hp i.val).mpr e))
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (fo _)).trans (expandTail sp rz off)
  have outer := (sum.subtype (·∉W)).tsum_le_tsum per ((big.1.subtype (·∉W)).mul_left (tail R))
  have sub := big.1.tsum_subtype_le g {i | i ∉ W} (fun _ => (Real.exp_pos _).le)
  rw [tsum_mul_left] at outer
  have right := outer.trans (mul_le_mul_of_nonneg_left (sub.trans big.2.2) tz)
  have inner : (∑ i∈W,w i*f i)≤∑ i∈W,f i := by
    apply sum_le_sum;intro i _
    apply mul_le_of_le_one_left (fz i)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
  change (∑ i∈W,w i*f i)+(∑' i : O,w i.val*f i.val)=(∑' i,w i*f i) at split
  rw [← split]
  exact add_le_add inner (right.trans_eq (by ring))

end GaussianSlice
#print axioms GaussianSlice.windowIff
#print axioms GaussianSlice.scaleBounds
#print axioms GaussianSlice.test
