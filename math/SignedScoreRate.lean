module

public import SignedPhysicalScore
public import ScoreSieveAccuracy

@[expose] public section

/-! Astra 6.2. Relative scalar score accuracy on all parents of a
single physical test. Maximum precision is taken over the actual band.
Both score cutoffs are evaluated with the parent-specific saddle. -/
noncomputable section
namespace SignedScoreRate
open Filter Finset Real FixedContentBand PhysicalPointTest PhysicalSmoothProjection
open SignedPhysicalScore ScaleUnitSieve TiltedPrimeBand TiltedLimits
open scoped BigOperators Classical Topology

theorem precisionAt {u v : ℝ} (u8 : 8≤u) (lo : u≤v) (hi : v≤2*u) :
    0≤PhysicalSmoothWindow.precision v ∧ PhysicalSmoothWindow.precision v≤
      (|PhysicalSmoothWindow.constant| *2^12)*(L u)^12/u := by
  have up : 0<u := by linarith only [u8]
  have vp := up.trans_le lo
  have lg := log_le_log (mul_pos (by norm_num : (0:ℝ)<8) vp)
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤8))
  have eq : log (8*(2*u))=log 2+L u := by rw [show 8*(2*u)=2*(8*u) by ring,log_mul (by norm_num) (mul_pos (by norm_num) up).ne'];rfl
  rw [eq] at lg
  have l := log_le_log (by norm_num : (0:ℝ)<2) (by nlinarith only [u8] : 2≤8*u)
  have cmp : L v≤2*L u := by dsimp only [L] at *;linarith only [lg,l]
  have lv : 0≤L v := log_nonneg (by nlinarith only [u8,lo] : 1≤8*v)
  have num := mul_le_mul (le_abs_self PhysicalSmoothWindow.constant) (pow_le_pow_left₀ lv cmp 12)
    (pow_nonneg lv _) (abs_nonneg _)
  refine ⟨nonnegPrecision vp,?_⟩
  apply (div_le_div_of_nonneg_right num vp.le).trans
  have poss : 0≤|PhysicalSmoothWindow.constant| *(2*L u)^12 := by positivity
  apply (div_le_div_of_nonneg_left poss up lo).trans_eq
  rw [mul_pow];ring

theorem allPrecision {e : ℕ} (o : Request e) (h x : ℕ) {u : ℝ} (u8 : 8≤u)
    (level : ∀p∈parents o h,u≤ index e x p ∧ index e x p≤2*u) :
    0≤precision o h x ∧ precision o h x≤(|PhysicalSmoothWindow.constant| *2^12)*(L u)^12/u := by
  cases o with
  | ordinary => exact precisionAt u8 (level 1 (by simp [parents])).1 (level 1 (by simp [parents])).2
  | band P ω w above pos wt =>
    let J := CompleteBandMoment.allowed P h
    let f := fun p => PhysicalSmoothWindow.precision (index e x p)
    let S := insert 0 (J.image f)
    have zero : (0:ℝ)∈S := mem_insert_self _ _
    change 0≤S.max' (insert_nonempty _ _) ∧ S.max' (insert_nonempty _ _)≤_
    refine ⟨le_max' _ _ zero,?_⟩
    apply max'_le
    intro z hz
    rcases mem_insert.mp hz with rfl|mem
    · positivity
    · obtain ⟨p,pj,rfl⟩ := mem_image.mp mem
      exact (precisionAt u8 (level p pj).1 (level p pj).2).2

theorem coefficient : ∃C : ℝ,∃j : ℕ,0<C ∧ ∀ᶠ u : ℝ in atTop,∀(e x h z k ν U len : ℕ)
    (o : Request e), u^10≤(z:ℝ) → log (2*(z:ℝ))≤(L u)^5 → (h.size:ℝ)≤u^4 →
    (L u)^2≤(k:ℝ) → (L u)^2≤(ν:ℝ) → (1+(z:ℝ))^(k+1)*((h:ℝ)*U/len)≤1/u →
    (∀p∈parents o h,u≤ index e x p ∧ index e x p≤2*u) → ∀p∈parents o h,1/2≤beta e x p →
    χ o h x len z k ν U (tau z) 1 p≤C*(L u)^j/u := by
  let A := |PhysicalSmoothWindow.constant| *2^12
  have az : 0≤A := by dsimp only [A];positivity
  obtain ⟨C,j,Cp,source⟩ := ScoreSieveAccuracy.relative A az
  obtain ⟨D,m,_,glob⟩ := ScoreSieveAccuracy.envelope
  refine ⟨C,j,Cp,?_⟩
  filter_upwards [source,glob,eventually_ge_atTop (8:ℝ)] with u price env u8
  intro e x h z k ν U len o zl zh bits order order' edge levels p _pj half
  obtain ⟨ez,eps⟩ := allPrecision o h x u8 levels
  obtain ⟨t1,step,_⟩ := env h z zl zh bits
  have g1 := t1.trans step
  have num : 0≤ShortFormula.error h z ν (beta e x p) (precision o h x) (tau z) 1 := by
    dsimp only [ShortFormula.error]
    have := Real.log_nonneg g1
    have := zero_le_one.trans g1
    positivity
  have den : 0≤UniformPattern.error z k h U len (tau z) 1 := by
    dsimp only [UniformPattern.error]
    have := Real.log_nonneg t1
    have := zero_le_one.trans t1
    positivity
  rw [χ,abs_of_nonneg (mul_nonneg (by norm_num) (add_nonneg num den))]
  exact price h z ν k U len _ _ zl zh bits half order' order ez eps edge

theorem cutoffs (A J : ℝ) (az : 0≤A) (_jz : 0≤J) :
    ∀ᶠ u : ℝ in atTop,∀(v U : ℕ) (β χ : ℝ),0<v → 0<U → 0≤χ → χ≤1/4 → β≤1 →
    1-β≤A/u → log v≤J*(L u)^16 → log U≤J*u*(L u)^5 →
    (1+χ)*(v:ℝ)^(1-β)≤2 ∧ (1+χ)*(U:ℝ)^(1-β)≤exp (1+A*J*(L u)^5) := by
  filter_upwards [polylog (4*A*J) 16 (by norm_num : (0:ℝ)<1),TiltedPhysicalBand.parameters] with u small par
  intro v U β χ vp Up cz ce bo tilt sv sU
  have up : 0<u := by linarith only [par.1]
  rw [Real.rpow_one] at small
  have p (m : ℕ) {w : ℝ} (cut : log m≤w) : (1-β)*log m≤A/u*w :=
    mul_le_mul tilt cut (log_natCast_nonneg _) (div_nonneg az up.le)
  have t := p v sv
  have a : (1-β)*log v≤1/4 := t.trans ((by
    rw [div_mul_eq_mul_div];apply (div_le_iff₀ up).mpr;linarith only [small] : A/u*(J*L u^16)≤1/4))
  have b := p U sU
  have b' : (1-β)*log U≤A*J*(L u)^5 := b.trans_eq (by field_simp [up.ne'] <;> ring)
  have eb : exp ((1-β)*log v)≤3/2 := by
    have t := exp_le_exp.mpr a
    have h := Real.add_one_le_exp (-(1/4):ℝ)
    rw [Real.exp_neg] at h
    have inv : (3/4:ℝ)≤1/exp (1/4) := by rw [one_div];linarith only [h]
    have val := (le_div_iff₀ (exp_pos _)).mp inv
    exact t.trans (by linarith only [val])
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr vp : 0<(v:ℝ)),Real.rpow_def_of_pos (Nat.cast_pos.mpr Up : 0<(U:ℝ))]
  rw [mul_comm (log (v:ℝ)),mul_comm (log (U:ℝ)),exp_add]
  have posχ : 0≤1+χ := by linarith only [cz]
  refine ⟨(mul_le_mul_of_nonneg_left eb posχ).trans (by linarith only [ce]),?_⟩
  exact mul_le_mul (by linarith only [Real.add_one_le_exp (1:ℝ),ce] : 1+χ≤exp 1)
    (exp_le_exp.mpr b') (exp_pos _).le (exp_pos _).le

end SignedScoreRate
#print axioms SignedScoreRate.coefficient
#print axioms SignedScoreRate.cutoffs
