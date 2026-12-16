module

public import MainReciprocalChildDebit
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-! Astra 6.2. Sum the actual marked linear child debit over all
prospective child primes of the active internal main step. -/
noncomputable section
namespace MainReciprocalChildSum

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainLocalCount
open FifthIncomingPublic MainSelectedBand MainNativeBandCalibration
open FifthOwnRationalPopulation (workScale rootScale rootIdentity)
open scoped Classical Topology BigOperators

set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

def childPrimes (N e : ℕ) (θ : ℝ) : Finset ℕ :=
  (Ioc (2^baseBits N) (2^next N e θ)).filter Nat.Prime

abbrev ChildPrime (N e : ℕ) (θ : ℝ) := {q : ℕ // q∈childPrimes N e θ}

theorem childData {N e : ℕ} {θ : ℝ} (q : ChildPrime N e θ) :
    q.val.Prime ∧ 2^baseBits N<q.val ∧ q.val≤2^next N e θ := by
  obtain ⟨h,prime⟩ := mem_filter.mp q.property
  exact ⟨prime,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩

theorem harmonic (N e : ℕ) (θ : ℝ) :
    (∑q : ChildPrime N e θ,(1:ℝ)/(q.val:ℝ))≤1+log (((2^next N e θ:ℕ):ℝ)) := by
  let Y : ℕ := 2^next N e θ
  have subset : childPrimes N e θ⊆Icc 1 Y := by
    intro q h
    have range := childData (⟨q,h⟩ : ChildPrime N e θ)
    exact mem_Icc.mpr ⟨range.1.pos,range.2.2⟩
  have bound := harmonic_le_one_add_log Y
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at bound
  simp only [Rat.cast_inv,Rat.cast_natCast] at bound
  rw [show (univ : Finset (ChildPrime N e θ))=(childPrimes N e θ).attach
      from Finset.univ_eq_attach (childPrimes N e θ)]
  rw [show (∑q∈(childPrimes N e θ).attach,(1:ℝ)/(q.val:ℝ))=∑q∈childPrimes N e θ,(1:ℝ)/(q:ℝ)
      from sum_attach (childPrimes N e θ) (fun q : ℕ => (1:ℝ)/(q:ℝ))]
  exact (sum_le_sum_of_subset_of_nonneg subset (fun q _ _ => div_nonneg zero_le_one (Nat.cast_nonneg q))).trans
    (by simpa only [one_div] using bound)

theorem harmonicBudget :
    ∀ᶠ N : ℕ in atTop,∀ e : ℕ,∀ θ : ℝ,e≤firstBits N → next N e θ≤e →
      8*(1+log (((2^next N e θ:ℕ):ℝ)))≤(D N)^(3:ℝ) := by
  filter_upwards [IntegerInputScales.geometry,FifthChildRationalPopulation.childExponent,
    Dtop.eventually_ge_atTop 8] with N geo child d8
  intro e θ ehi cut
  let d := D N
  have d0 : 0<d := zero_lt_one.trans_le geo.1
  have x1 : 1≤rootScale N := one_le_rpow geo.1 (by norm_num)
  have W0 : 0≤workScale N :=
    mul_nonneg (zero_le_one.trans x1) (mul_nonneg (rpow_nonneg d0.le _) (zero_le_one.trans geo.2.1))
  have Wle := (le_mul_of_one_le_left W0 x1).trans_eq (rootIdentity geo.1 geo.2.1)
  have logN : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have Wd : workScale N≤d^2 := by
    rw [logN] at Wle
    exact Wle.trans ((mul_le_mul_of_nonneg_left geo.2.2.2.2 d0.le).trans_eq (by ring))
  have upper : (2^next N e θ:ℕ)≤childY N :=
    Nat.pow_le_pow_right (by decide) (cut.trans ehi)
  have y := (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr upper)).trans child.2.1
  have h : 1+log (((2^next N e θ:ℕ):ℝ))≤d^2 := by
    have d2 : (8:ℝ)^2≤d^2 := pow_le_pow_left₀ (by norm_num) d8 2
    linarith only [y,Wd,d2]
  have b := mul_le_mul_of_nonneg_right d8 (sq_nonneg d)
  change 8*(1+log (((2^next N e θ:ℕ):ℝ)))≤d^(3:ℝ)
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (b.trans_eq (by ring))

/-- Exact harmonic and polynomial forms of the summed debit. The bad
predicate and point mask may inspect the common public tape at each prime. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n e : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀J : Finset ℕ,J⊆valid N e θ →
    ∀ (A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let u := originalSampler N large sp
    let f := fieldForm A
    ∀ (bad : (q : ChildPrime N e θ)→MarkFunction q.val Prop)
      (keep : (q : ChildPrime N e θ)→ℕ→PointMask q.val),
    let mass := fun q : ChildPrime N e θ =>
      letI : Fact q.val.Prime := ⟨(childData q).1⟩
      markedMean u (M N) f (fun Q r s xs => if bad q Q r s xs then 1 else 0)
    let loss := fun q : ChildPrime N e θ =>
      letI : Fact q.val.Prime := ⟨(childData q).1⟩
      let I := MainReciprocalChildDebit.incoming (e:=e) N θ A J (keep q)
      markedMean u (M N) f (fun Q r s xs => if bad q Q r s xs then I Q r s xs else 0)
    let E := ∑q : ChildPrime N e θ,mass q/(q.val:ℝ)
    let δ := (D N)^(-(7/2:ℝ)*B N)
    (∑q : ChildPrime N e θ,loss q)≤(D N)^(17135:ℝ)*E+
      8*(D N)^(134:ℝ)*δ*(1+log (((2^next N e θ:ℕ):ℝ))) ∧
    (∑q : ChildPrime N e θ,loss q)≤(D N)^(17135:ℝ)*E+(D N)^(137:ℝ)*δ := by
  filter_upwards [MainReciprocalChildDebit.original rh grh,harmonicBudget,printedStep,
    IntegerInputScales.geometry] with N charge cash step geo
  intro n e deg elo ehi rough θ J subJ A large sp u f bad keep mass loss E δ
  let d := D N
  let P := d^(134:ℝ)
  let K := d^(17001:ℝ)
  have Dp : 0<d := zero_lt_one.trans_le geo.1
  have P0 : 0≤P := rpow_nonneg Dp.le _
  have δ0 : 0≤δ := rpow_nonneg Dp.le _
  have per (q : ChildPrime N e θ) : loss q≤(K*P)*(mass q/(q.val:ℝ))+(8*P*δ)*(1/(q.val:ℝ)) := by
    obtain ⟨pr,lo,hi⟩ := childData q
    have h := (charge n e q.val deg elo ehi pr lo.le rough hi J subJ A large sp (bad q) (keep q)).1
    exact h.trans_eq (show (K*mass q+8*δ)*(P/(q.val:ℝ))=_ by ring)
  have sum := sum_le_sum (s:=(univ : Finset (ChildPrime N e θ))) (fun q _ => per q)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at sum
  have KP : K*P=d^(17135:ℝ) := by
    dsimp only [K,P]
    rw [←rpow_add Dp]
    norm_num
  rw [KP] at sum
  have err0 : 0≤8*P*δ := mul_nonneg (mul_nonneg (by norm_num) P0) δ0
  have sharp := sum.trans (add_le_add_right (mul_le_mul_of_nonneg_left (harmonic N e θ) err0) _)
  refine ⟨sharp,sharp.trans (add_le_add_right ?_ _)⟩
  have raw := cash e θ ehi (step e elo ehi).2.2.1
  calc
    _ = (P*δ)*(8*(1+log (((2^next N e θ:ℕ):ℝ)))) := by ring
    _ ≤ (P*δ)*d^(3:ℝ) := mul_le_mul_of_nonneg_left raw (mul_nonneg P0 δ0)
    _ = (P*d^(3:ℝ))*δ := by ring
    _ = _ := by
      dsimp only [P]
      rw [←rpow_add Dp]
      norm_num [d]

end MainReciprocalChildSum

#print axioms MainReciprocalChildSum.harmonic
#print axioms MainReciprocalChildSum.original
