module

public import RootLikelihood
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Truncation and bounded rejection of the coefficient Gaussian. -/

open GaussianFibres RootLikelihood Finset
open scoped Classical
namespace BoundedGaussian


/-- A uniform comparison of the total mass at scales s and 2s. -/
theorem coarseTotal {s : ℝ} (hs : 1≤s) : s/3 ≤ total s ∧ total s≤2*s := by
  have pos : 0<s := by linarith
  have pi3 := Real.pi_gt_three
  have em := Real.add_one_le_exp Real.pi
  have r : Real.exp (-Real.pi) ≤ 1/4 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e : thetaError 1 ≤ 2/3 := by
    unfold thetaError
    simp only [one_pow,mul_one]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have en := (thetaErrorAntitone (by norm_num : (0:ℝ)<1) hs).trans e
  have h := scalarBounds pos 0
  simp only [zero_add] at h
  change s*(1-thetaError s) ≤ total s ∧ total s ≤ s*(1+thetaError s) at h
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left en pos.le]

theorem summableGaussian {s : ℝ} (hs : 1≤s) : Summable fun z : ℤ => gaussian s z := by
  by_contra hn
  have h := (coarseTotal hs).1
  rw [total,tsum_eq_zero_of_not_summable hn] at h
  linarith

/-- Exponentially small tail, uniform in the integer size of the support.
It uses a second Gaussian at width 2s, avoiding any dependence on s in
the normalised tail probability. -/
theorem tail {s L : ℝ} (hs : 1≤s) (hL : 0≤L) :
    (∑' z : {z : ℤ // L < |(z:ℝ)|}, gaussian s z.1) ≤
      12*Real.exp (-Real.pi*(L/s)^2/2)*total s := by
  let S := {z : ℤ | L < |(z:ℝ)|}
  let scale := Real.exp (-Real.pi*(L/s)^2/2)
  have sp : 0<s := by linarith
  have each (z : S) : gaussian s z.1 ≤ scale*gaussian (2*s) z.1 := by
    dsimp only [gaussian,scale]
    rw [← Real.exp_add,Real.exp_le_exp]
    have hz : L < |(z.1:ℝ)| := z.property
    have h := div_le_div_of_nonneg_right hz.le sp.le
    have hsqr : (L/s)^2 ≤ ((z.1:ℝ)/s)^2 := by
      have t : 0≤L/s := div_nonneg hL sp.le
      have h' : L/s ≤ |(z.1:ℝ)/s| := by simpa only [abs_div,abs_of_pos sp] using h
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_nonneg t (abs_nonneg ((z.1:ℝ)/s))),sq_abs ((z.1:ℝ)/s)]
    have dd : ((z.1:ℝ)/(2*s))^2 = ((z.1:ℝ)/s)^2/4 := by ring
    rw [dd]
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hsqr),
      mul_nonneg Real.pi_pos.le (sq_nonneg ((z.1:ℝ)/s))]
  have h1 := (summableGaussian hs).subtype (· ∈ S)
  have h2 := (summableGaussian (by linarith : 1≤2*s)).subtype (· ∈ S)
  have h3 := h1.tsum_le_tsum each (h2.mul_left scale)
  rw [tsum_mul_left] at h3
  have sub := (summableGaussian (by linarith : 1 ≤ 2*s)).tsum_subtype_le
    (fun z : ℤ => gaussian (2*s) z) S (fun _ => (Real.exp_pos _).le)
  have a := (coarseTotal hs).1
  have b := (coarseTotal (show 1≤2*s by linarith)).2
  have r : total (2*s)≤12 * total s := by linarith
  exact (h3.trans (mul_le_mul_of_nonneg_left (sub.trans r) (Real.exp_pos _).le)).trans (le_of_eq (by ring))


/-- Finite atom rounding and removal of the Gaussian tail. -/
theorem roundedMass (sigma H : ℕ) (hs : 1≤sigma) (w : ℤ → ℝ) (eta : ℝ)
    (rounds : ∀ z ∈ Icc (-(H:ℤ)) (H:ℤ),
      0≤gaussian sigma z - w z ∧ gaussian sigma z - w z≤eta) :
    let S := Icc (-(H:ℤ)) (H:ℤ)
    total sigma-∑ z ∈ S,w z ≤ (S.card:ℝ)*eta +
      12*Real.exp (-Real.pi*((H:ℝ)/sigma)^2/2)*total sigma := by
  let S := Icc (-(H:ℤ)) (H:ℤ)
  have hs' : (1:ℝ)≤sigma := by exact_mod_cast hs
  have split := (summableGaussian hs').sum_add_tsum_subtype_compl S
  have dif := Finset.sum_le_sum (s:=S) (fun z hz => (rounds z hz).2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at dif
  let equiv : {z : ℤ // z ∉ S} ≃ {z : ℤ // (H:ℝ) < |(z:ℝ)|} := Equiv.subtypeEquivRight (fun z => by
    rw [← Int.cast_abs]
    have cast : (H:ℝ)<((|z|:ℤ):ℝ) ↔ (H:ℤ) < |z| := by exact_mod_cast Iff.rfl
    rw [cast,lt_abs]
    simp only [S,mem_Icc,not_and_or,not_le]
    omega)
  have ht := equiv.tsum_eq (fun z => gaussian sigma z.1)
  change (∑' z : {z : ℤ // z ∉ S}, gaussian sigma z.1)=_ at ht
  have tr := tail (s:=(sigma:ℝ)) (L:=(H:ℝ)) hs' (Nat.cast_nonneg _)
  change _ = total sigma at split
  rw [ht] at split
  change total sigma-∑ z ∈ S,w z ≤ _
  linarith

/-- Normalising a pointwise smaller law costs at most its missing mass.
The two event and complement inequalities hold for every event. -/
theorem renormalize {a b A B : ℝ} (hA : 0<A) (hB : 0<B) (_a0 : 0≤a) (b0 : 0≤b)
    (_aA : a≤A) (bB : b≤B) (leak : b≤a) (outside : B-b≤A-a) :
    |b/B-a/A| ≤ (A-B)/A := by
  have ab : B≤A := by linarith
  have l : 0≤b/B := div_nonneg b0 hB.le
  have u : b/B≤1 := (div_le_one hB).mpr bB
  have bounded := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr ab)
  have nonneg := mul_nonneg (sub_nonneg.mpr ab) l
  have eq : b/B-a/A=((A-B)*(b/B)-(a-b))/A := by field_simp; ring
  rw [eq,abs_div,abs_of_pos hA]
  apply div_le_div_of_nonneg_right _ hA.le
  rw [abs_le]
  constructor <;> linarith

/-- The event discrepancy after conditioning on E. P and Q are the
probabilities of E, a and b those of the intersection with the test event.
There is no independence hypothesis and the denominator is the ideal P. -/
theorem condition {P Q a b delta : ℝ} (hp : 0<P) (hq : 0<Q) (b0 : 0≤b) (bQ : b≤Q)
    (event : |b-a|≤delta) (conditionMass : |Q-P|≤delta) :
    |b/Q-a/P| ≤ 2*delta/P := by
  have f : 0≤b/Q := div_nonneg b0 hq.le
  have h : b/Q≤1 := (div_le_one hq).mpr bQ
  have eq : b/Q-a/P=((b-a)+(b/Q)*(P-Q))/P := by field_simp; ring
  rw [eq,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  have q := abs_add_le (b-a) (b/Q*(P-Q))
  rw [abs_mul,abs_of_nonneg f,abs_sub_comm P Q] at q
  calc
    _ ≤ _ := q
    _ ≤ delta+1*delta := add_le_add event (mul_le_mul h conditionMass (abs_nonneg _) zero_le_one)
    _ = _ := by ring

/-- Distribution of a bounded rejection loop for an arbitrary test event.
Each trial accepts and hits that event with probability hit and rejects with
probability 1-rate. The terminal failure may itself belong to the event. -/
def trial (rate hit failed : ℝ) : ℕ → ℝ
  | 0 => failed
  | k+1 => hit+(1-rate)*trial rate hit failed k

theorem trialLaw (rate hit failed : ℝ) (pos : 0<rate) (k : ℕ) :
    trial rate hit failed k = (1-(1-rate)^k)*(hit/rate)+(1-rate)^k*failed := by
  induction k with
  | zero => simp [trial]
  | succ k ih =>
    rw [trial,ih,pow_succ]
    field_simp; ring

theorem exhaustion {rate : ℝ} (_r0 : 0≤rate) (r1 : rate≤1) (k : ℕ) :
    (1-rate)^k≤Real.exp (-(k:ℝ)*rate) := by
  have h := pow_le_pow_left₀ (sub_nonneg.mpr r1) (Real.one_sub_le_exp_neg rate) k
  rw [← Real.exp_nat_mul] at h
  exact h.trans_eq (congrArg Real.exp (by ring))

#print axioms condition
#print axioms roundedMass
#print axioms trialLaw

#print axioms tail
end BoundedGaussian
