module

public import BoundedGaussian
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The difference of the capped and ideal Gaussian experiments on arbitrary bounded tests. -/
open GaussianFibres RootLikelihood BoundedGaussian Finset
open scoped Classical
namespace SamplerTransfer

def Test (f : Option ℤ → ℝ) := ∀ z, 0≤f z ∧ f z≤1

noncomputable def idealRaw (s : ℝ) (f : Option ℤ → ℝ) : ℝ := ∑' z : ℤ,gaussian s z * f (some z)
noncomputable def ideal (s : ℝ) (f : Option ℤ → ℝ) := idealRaw s f/total s
noncomputable def draw (S : Finset ℤ) (w : ℤ → ℝ) (M : ℝ) (k : ℕ) (f : Option ℤ → ℝ) : ℝ :=
  trial ((∑ z ∈ S,w z)/M) ((∑ z ∈ S,w z*f (some z))/M) (f none) k

theorem summableTest {s : ℝ} (hs : 1≤s) {f : Option ℤ → ℝ} (hf : Test f) :
    Summable fun z : ℤ => gaussian s z*f (some z) := by
  exact Summable.of_nonneg_of_le (fun z => mul_nonneg (Real.exp_pos _).le (hf _).1)
    (fun z => mul_le_of_le_one_right (Real.exp_pos _).le (hf _).2) (summableGaussian hs)

theorem complement {s : ℝ} (hs : 1≤s) {f : Option ℤ → ℝ} (hf : Test f) :
    idealRaw s (fun z => 1-f z)=total s-idealRaw s f := by
  simp only [idealRaw,total,mul_sub,mul_one]
  exact (summableGaussian hs).tsum_sub (summableTest hs hf)

theorem boundedIdeal {s : ℝ} (hs : 1≤s) {f : Option ℤ → ℝ} (hf : Test f) :
    0≤ ideal s f ∧ ideal s f≤1 := by
  have t0 : 0<total s := by linarith [(coarseTotal hs).1]
  constructor
  · apply div_nonneg _ t0.le
    exact tsum_nonneg (fun z => mul_nonneg (Real.exp_pos _).le (hf _).1)
  · apply (div_le_one t0).mpr
    exact (summableTest hs hf).tsum_le_tsum
      (fun z => mul_le_of_le_one_right (Real.exp_pos _).le (hf _).2) (summableGaussian hs)

theorem dominatedRaw {s : ℝ} (hs : 1≤s) (S : Finset ℤ) (w : ℤ → ℝ)
    (dom : ∀ z∈S,w z≤gaussian s z) {f : Option ℤ → ℝ} (hf : Test f) :
    ∑ z ∈ S,w z*f (some z)≤ idealRaw s f :=
  (sum_le_sum (fun z hz => mul_le_mul_of_nonneg_right (dom z hz) (hf _).1)).trans
    ((summableTest hs hf).sum_le_tsum S (fun _ _ => mul_nonneg (Real.exp_pos _).le (hf _).1))

theorem rawBounds (S : Finset ℤ) (w : ℤ → ℝ) (w0 : ∀ z∈S,0≤w z)
    {f : Option ℤ → ℝ} (hf : Test f) :
    0≤∑ z ∈ S,w z*f (some z) ∧ (∑ z ∈ S,w z*f (some z))≤∑ z ∈ S,w z :=
  ⟨sum_nonneg (fun z hz => mul_nonneg (w0 z hz) (hf _).1),
   sum_le_sum (fun z hz => mul_le_of_le_one_right (w0 z hz) (hf _).2)⟩

theorem cappedInterval {rate hit fail : ℝ} (_r0 : 0≤rate) (r1 : rate≤1)
    (h0 : 0≤hit) (hr : hit≤rate) (f0 : 0≤fail) (f1 : fail≤1) (k : ℕ) :
    0≤trial rate hit fail k ∧ trial rate hit fail k≤1 := by
  induction k with
  | zero => exact ⟨f0,f1⟩
  | succ k ih =>
    rw [trial]
    exact ⟨add_nonneg h0 (mul_nonneg (by linarith) ih.1),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr r1) ih.2]⟩

theorem boundedDraw (S : Finset ℤ) (w : ℤ → ℝ) (M : ℝ) (k : ℕ) (M0 : 0<M)
    (w0 : ∀ z∈S,0≤w z) (cap : (∑ z ∈ S,w z)≤M) {f : Option ℤ → ℝ} (hf : Test f) :
    0≤draw S w M k f ∧ draw S w M k f≤1 := by
  obtain ⟨lo,hi⟩ := rawBounds S w w0 hf
  apply cappedInterval _ ((div_le_one M0).mpr cap) (div_nonneg lo M0.le)
    (div_le_div_of_nonneg_right hi M0.le) (hf _).1 (hf _).2
  exact div_nonneg (sum_nonneg w0) M0.le

/-- No pointwise lower bound on a truncated tail is needed. Both the
retained contribution of a test and of its complement are dominated. -/
theorem oneCoordinate {s : ℝ} (hs : 1≤s) (S : Finset ℤ) (w : ℤ → ℝ) (M : ℝ) (k : ℕ)
    (w0 : ∀ z∈S,0≤w z) (dom : ∀ z∈S,w z≤gaussian s z)
    (B0 : 0<∑ z ∈ S,w z) (cap : (∑ z ∈ S,w z)≤M)
    {f : Option ℤ → ℝ} (hf : Test f) :
    let B := ∑ z ∈ S,w z
    |draw S w M k f-ideal s f|≤(total s-B)/total s+Real.exp (-(k:ℝ)*(B/M)) := by
  let B := ∑ z ∈ S,w z
  let b := ∑ z ∈ S,w z*f (some z)
  have A0 : 0<total s := by linarith [(coarseTotal hs).1]
  have M0 : 0<M := B0.trans_le cap
  have Bp : 0<B := B0
  have rp : 0<B/M := div_pos Bp M0
  have r1 : B/M≤1 := (div_le_one M0).mpr cap
  obtain ⟨b0,bB⟩ := rawBounds S w w0 hf
  have prob0 : 0≤b/B := div_nonneg b0 Bp.le
  have prob1 : b/B≤1 := (div_le_one Bp).mpr bB
  have comp : Test (fun z => 1-f z) := fun z => ⟨sub_nonneg.mpr (hf z).2,sub_le_self _ (hf z).1⟩
  have outside := dominatedRaw hs S w dom comp
  simp only [mul_sub,mul_one,sum_sub_distrib] at outside
  rw [complement hs hf] at outside
  have bounds := boundedIdeal hs hf
  have ra : 0≤ idealRaw s f := tsum_nonneg (fun z => mul_nonneg (Real.exp_pos _).le (hf (some z)).1)
  have rA : idealRaw s f≤total s := (div_le_one A0).mp bounds.2
  have nrm := renormalize A0 Bp ra b0 rA bB (dominatedRaw hs S w dom hf) outside
  have df : |f none-b/B|≤1 := abs_le.mpr ⟨by linarith [(hf none).1],by linarith [(hf none).2]⟩
  have eq : draw S w M k f-ideal s f =
      (b/B-ideal s f)+(1-B/M)^k*(f none-b/B) := by
    unfold draw
    rw [trialLaw _ _ _ rp]
    change _*(b/M/(B/M))+_-_ = _
    rw [show b/M/(B/M)=b/B by field_simp]
    ring
  change _≤(total s-B)/_+_
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr r1) _)]
  apply add_le_add nrm
  exact (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr r1) _) df).trans (exhaustion rp.le r1 k)

theorem idealLip {s η : ℝ} (hs : 1≤s) {f g : Option ℤ→ℝ} (hf : Test f) (hg : Test g)
    (close : ∀ z, |f z-g z|≤η) : |ideal s f-ideal s g|≤η := by
  have t0 : 0<total s := by linarith [(coarseTotal hs).1]
  have oneSide (u v : Option ℤ→ℝ) (hu : Test u) (hv : Test v)
      (cmp : ∀ z,u z≤v z+η) : ideal s u≤ ideal s v+η := by
    have h := (summableTest hs hu).tsum_le_tsum (fun z : ℤ => show gaussian s z*u (some z)≤
        gaussian s z*v (some z)+gaussian s z*η by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (cmp _) (Real.exp_pos _).le)
      ((summableTest hs hv).add ((summableGaussian hs).mul_right η))
    rw [(summableTest hs hv).tsum_add ((summableGaussian hs).mul_right η),tsum_mul_right] at h
    change idealRaw s u≤ idealRaw s v+total s*η at h
    unfold ideal
    rw [div_le_iff₀ t0,add_mul,div_mul_cancel₀ _ t0.ne']
    linarith
  rw [abs_le]
  constructor
  · have h := oneSide g f hg hf (fun z => by linarith [(abs_le.mp (close z)).1])
    linarith
  · have h := oneSide f g hf hg (fun z => by linarith [(abs_le.mp (close z)).2])
    linarith

/-- Independent coordinate experiments. A final test on the list can
collapse every list containing a failure to the same public outcome. -/
noncomputable def vector (P : (Option ℤ→ℝ)→ℝ) : ℕ→(List (Option ℤ)→ℝ)→ℝ
  | 0,f => f []
  | d+1,f => P (fun z => vector P d (fun xs => f (z::xs)))

theorem vectorRange (P : (Option ℤ→ℝ)→ℝ) (closed : ∀ f, Test f → 0≤P f ∧ P f≤1)
    (d : ℕ) (f : List (Option ℤ)→ℝ) (hf : ∀ xs,0≤f xs ∧ f xs≤1) :
    0≤vector P d f ∧ vector P d f≤1 := by
  induction d generalizing f with
  | zero => exact hf []
  | succ d ih => exact closed _ (fun z => ih _ (fun xs => hf (z::xs)))

theorem productTransfer {s : ℝ} (hs : 1≤s) (S : Finset ℤ) (w : ℤ → ℝ) (M : ℝ) (k : ℕ)
    (w0 : ∀ z∈S,0≤w z) (dom : ∀ z∈S,w z≤gaussian s z)
    (B0 : 0<∑ z ∈ S,w z) (cap : (∑ z ∈ S,w z)≤M)
    (d : ℕ) (f : List (Option ℤ)→ℝ) (hf : ∀ xs,0≤f xs ∧ f xs≤1) :
    let B := ∑ z ∈ S,w z
    |vector (draw S w M k) d f-vector (ideal s) d f| ≤
      d*((total s-B)/total s+Real.exp (-(k:ℝ)*(B/M))) := by
  let P := draw S w M k
  let Q := ideal s
  let δ := (total s-(∑ z ∈ S,w z))/total s+Real.exp (-(k:ℝ)*((∑ z ∈ S,w z)/M))
  have hP : ∀ u, Test u → 0≤P u ∧ P u≤1 := fun _ hu =>
    boundedDraw S w M k (B0.trans_le cap) w0 cap hu
  have hQ : ∀ u, Test u → 0≤Q u ∧ Q u≤1 := fun _ hu => boundedIdeal hs hu
  change |vector P d f-vector Q d f|≤d*δ
  induction d generalizing f with
  | zero => simp [vector]
  | succ d ih =>
    let fP (z : Option ℤ) := vector P d (fun xs => f (z::xs))
    let fQ (z : Option ℤ) := vector Q d (fun xs => f (z::xs))
    have fp : Test fP := fun z => vectorRange P hP d _ (fun xs => hf (z::xs))
    have fq : Test fQ := fun z => vectorRange Q hQ d _ (fun xs => hf (z::xs))
    have step : |P fP-Q fP|≤δ := oneCoordinate hs S w M k w0 dom B0 cap fp
    have rest : |Q fP-Q fQ|≤d*δ := idealLip hs fp fq (fun z => ih _ (fun xs => hf (z::xs)))
    change |P fP-Q fQ|≤(↑(d+1):ℝ)*δ
    exact (abs_sub_le _ (Q fP) _).trans (by push_cast; linarith)

#print axioms productTransfer
#print axioms oneCoordinate
end SamplerTransfer
