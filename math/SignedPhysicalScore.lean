module

public import PhysicalDeterminantPrices
public import PhysicalPointTest

@[expose] public section

/-! Astra 6.2. The exact mean on every score of the original unit cell
from ordinary RH, for both tests. A band retains its own saddle at
each allowed parent, with the physical unit modulus and score. -/
noncomputable section
namespace SignedPhysicalScore
open Filter Finset Real FixedContentBand PhysicalPointTest PhysicalSmoothProjection ScalarPopulations
open PhysicalSignedPhase SaddleFormula DeterminantExceptions TiltedPrimeBand TiltedLimits
open ContentProjection
open scoped BigOperators Classical Topology

def parents {e : ℕ} (o : Request e) (h : ℕ) : Finset ℕ :=
  match o with
  | .ordinary => {1}
  | .band P _ _ _ _ _ => CompleteBandMoment.allowed P h

def rate {e : ℕ} (o : Request e) (p : ℕ) : ℝ :=
  match o with
  | .ordinary => 1
  | .band _ _ w _ _ _ => w p/p

def precision {e : ℕ} (o : Request e) (h x : ℕ) :=
  match o with
  | .ordinary => PhysicalSmoothWindow.precision (index e x 1)
  | .band P _ _ _ _ _ => bandPrecision (CompleteBandMoment.allowed P h) (index e x)

def χ {e : ℕ} (o : Request e) (h x len z k ν U : ℕ) (τ A : ℝ) (p : ℕ) :=
  |2*(ShortFormula.error h z ν (beta e x p) (precision o h x) τ A+UniformPattern.error z k h U len τ A)|

def correctedRef {e : ℕ} (o : Request e) (h x : ℕ) :=
  ∑p∈parents o h,rate o p*corrected (dens e x p) (beta e x p) h (2^e)

structure Scale (T τ : ℝ) (e x len z ν U p : ℕ) : Prop where
  large : T≤ index e x p
  low : index e x p≤log (((2^e:ℕ):ℝ))
  high : log (((2^e:ℕ):ℝ))≤(index e x p)^4
  r0 : exp (-(eta (index e x p)))≤(len:ℝ)/x
  r1 : (len:ℝ)/x≤1/(index e x p)
  room : log ((U*max (z^ν) (2^e):ℕ):ℝ)≤log (((2^e:ℕ):ℝ))*(L (index e x p))^5
  tilt : -(beta e x p)≤ -1+τ

theorem weights {e : ℕ} (o : Request e) (h p : ℕ) (hp : p∈parents o h) : 0≤rate o p := by
  cases o with
  | ordinary => exact zero_le_one
  | band P ω w above pos wt => exact div_nonneg (pos.le.trans (wt p (mem_filter.mp hp).1).1) (Nat.cast_nonneg p)

theorem fromRH (rh : RiemannHypothesis) :
    ∃T : ℝ,0<T ∧ ∀(e x len z h U k ν : ℕ) (o : Request e) (τ A : ℝ),64≤e → 0<x → 0<len →
    0<z → 0<h → z≤2^e → 0<τ → τ≤1/2 → τ*log (2*(z:ℝ))≤A →
    UniformPattern.error z k h U len τ A≤1/2 →
    (∀p∈parents o h,Scale T τ e x len z ν U p) → ∀s,s∣modulus z h → s≤U →
    let Q := modulus z h
    let D := mean (cell x len h) (fun n => n.gcd Q) (test o).read s
    let V p := shape (dens e x p) (beta e x p) h (2^e) Q s
    |D-∑p∈parents o h,rate o p*V p|≤∑p∈parents o h,χ o h x len z k ν U τ A p*(rate o p*V p) := by
  obtain ⟨T₁,one⟩ := eventually_atTop.mp (PhysicalSmoothProjection.ordinary rh)
  obtain ⟨T₂,tp,band⟩ := PhysicalSmoothProjection.marked rh
  refine ⟨max T₁ T₂,tp.trans_le (le_max_right _ _),?_⟩
  intro e x len z h U k ν o τ A wide xp lp zp hp zy tpos thalf tlog tiny pars s sq su Q D V
  have vp (p : ℕ) (pr : -(beta e x p)≤ -1+τ) : 0≤V p := by
    have rb : 0≤dens e x p := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have bp : 0<beta e x p := by linarith only [pr,thalf]
    change 0≤corrected _ _ _ _*(s:ℝ)^_*SmoothSieveTransfer.signed (Q/s).primeFactors _/ProgressionSieve.density (Q/s).primeFactors
    apply div_nonneg (mul_nonneg (mul_nonneg (PhysicalScalarClipping.correctedNonneg _ _ _ _ rb bp)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (SaddleFormula.signedPos _ (fun p ph => Nat.prime_of_mem_primeFactors ph) bp).le)
    exact (PatternFrequency.densityPositive _ (fun p ph => Nat.prime_of_mem_primeFactors ph)).le
  have cut (p) (b : Scale (max T₁ T₂) τ e x len z ν U p) :
      log ((s*max (z^ν) (2^e):ℕ):ℝ)≤log (((2^e:ℕ):ℝ))*(L (index e x p))^5 := by
    have pos : 0<s*max (z^ν) (2^e) := Nat.mul_pos (Nat.pos_of_dvd_of_pos sq (modulusPos z h))
      ((pow_pos (by decide : 0<(2:ℕ)) e).trans_le (le_max_right _ _))
    exact (log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr (Nat.mul_le_mul_right _ su))).trans b.room
  cases o with
  | ordinary =>
    let u := index e x 1
    have b := pars 1 (by simp [parents])
    have yp : 0<log (((2^e:ℕ):ℝ)) := log_pos (by exact_mod_cast (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : e≠0)))
    have eq : u*log (((2^e:ℕ):ℝ))=log (x:ℝ) := by dsimp only [u,index];rw [div_mul_cancel₀ _ yp.ne'];simp
    have ex : -(SmoothRatios.saddle e (log (x:ℝ)))≤ -1+τ := by simpa [beta] using b.tilt
    have h₁ := one u ((le_max_left _ _).trans b.large) e x len z h s U k ν τ A wide xp lp zp hp sq su
      zy eq b.low b.high b.r0 b.r1 (cut 1 b) tpos thalf tlog ex tiny
    simp only [parents,sum_singleton,rate,one_mul]
    apply (le_trans (b:=2*(ShortFormula.error h z ν (beta e x 1) (precision (Request.ordinary (e:=e)) h x) τ A+
      UniformPattern.error z k h U len τ A)*V 1) ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (vp 1 b.tilt)))
    simpa only [D,V,Q,u,test,Test.read,FixedContentBand.dens,beta,Nat.cast_one,div_one,precision] using h₁
  | band P ω w above pos wt =>
    let J := CompleteBandMoment.allowed P h
    have ps (p) (pj : p∈CompleteBandMoment.band P) := (mem_filter.mp pj).2
    have source := band e x len z h s U k ν J w τ A wide xp lp zp hp sq su zy tpos thalf tlog tiny
      (fun p pj => by
        have prime := ps p (mem_filter.mp pj).1
        have b := pars p pj
        exact ⟨prime,above.trans_lt (mem_Ioc.mp (mem_filter.mp (mem_filter.mp pj).1).1).1,
          prime.coprime_iff_not_dvd.mpr (mem_filter.mp pj).2,pos.le.trans (wt p (mem_filter.mp pj).1).1,
          (le_max_right _ _).trans b.large,b.low,b.high,b.r0,b.r1,cut p b,b.tilt⟩)
    have eq := RetainedScalarCharge.unitBand x len h Q s (2^e) (CompleteBandMoment.band P) w ps
    change |mean _ _ (marked _ (CompleteBandMoment.band P) w) s-_|≤_
    rw [eq]
    apply source.trans (sum_le_sum ?_)
    intro p pj
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg
      (div_nonneg (pos.le.trans (wt _ (mem_filter.mp pj).1).1) (Nat.cast_nonneg p)) (vp p (pars p pj).tilt))

end SignedPhysicalScore
#print axioms SignedPhysicalScore.fromRH
