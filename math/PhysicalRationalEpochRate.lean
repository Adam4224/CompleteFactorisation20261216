module

public import PhysicalRationalEpochTape

@[expose] public section

/-! Astra 6.2. The two actual heights have uniformly live rational ranks.
Their original accepted payoff is reduced only by the product of
independent survival probabilities. -/
noncomputable section
namespace PhysicalRationalEpochRate

open PhysicalRationalEpochTape OriginalRationalFieldDraw OriginalRationalFieldCap
open Filter Real FifthIncoming FifthOwnRationalPopulation FifthWindowCase
open FifthIncomingNormalization (M)
open AuxiliaryPrintedScales AuxiliaryPrintedProfile
open OriginalAuxiliaryPool (FieldDraw)
open scoped Classical Topology
set_option maxHeartbeats 2700000
set_option maxRecDepth 14500

def slotPrice (N : ℕ) : ℝ := 2*exp (-((N.size:ℝ)^2/16))

theorem live_bounds (M b : ℕ) : 0≤live M b ∧ live M b≤1 := by
  have qlo : 0≤primeRate M := by unfold primeRate; positivity
  have rlo : 0≤offsetRate M := by unfold offsetRate; positivity
  have qhi := primeRateAtMostOne M
  have rhi := offsetRateAtMostOne M
  have q : 0≤1-(1-primeRate M)^b^3 := sub_nonneg.mpr (pow_le_one₀ (n := _) (sub_nonneg.mpr qhi) (by linarith))
  have r : 0≤1-(1-offsetRate M)^b^2 := sub_nonneg.mpr (pow_le_one₀ (n := _) (sub_nonneg.mpr rhi) (by linarith))
  have q1 : 1-(1-primeRate M)^b^3≤1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr qhi) _)
  have r1 : 1-(1-offsetRate M)^b^2≤1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr rhi) _)
  exact ⟨mul_nonneg q r,(mul_le_mul q1 r1 r zero_le_one).trans_eq (one_mul _)⟩

theorem slot_loss (rh : RiemannHypothesis) {M N : ℕ} (large : 32≤M) (height : M≤N)
    (price : primePrice M≤(M:ℝ)/32) (env : 0<envSize M) :
    1-live M N.size≤slotPrice N := by
  have p := single rh large height price
  rw [exhaustedMass env] at p
  exact p

private theorem power_loss {a : ℝ} (h0 : 0≤a) (h1 : a≤1) (k : ℕ) :
    1-a^k≤(k:ℝ)*(1-a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    have ha := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) h0 h1) (sub_nonneg.mpr h1)
    linarith only [ih,ha]

theorem total_loss (rh : RiemannHypothesis) {N : ℕ}
    (main : 32≤M N) (aux : 32≤height d N) (mN : M N≤N) (aN : height d N≤N)
    (mainPrice : primePrice (M N)≤(M N:ℝ)/32)
    (auxPrice : primePrice (height d N)≤(height d N:ℝ)/32)
    (mainEnv : 0<envSize (M N)) (auxEnv : 0<envSize (height d N)) :
    1-((N.size:ℝ)+1)*slotPrice N≤totalLive N := by
  let s := live (M N) N.size
  let t := live (height d N) N.size
  have hb := live_bounds (M N) N.size
  have ht := live_bounds (height d N) N.size
  have h₁ : 1-s≤slotPrice N := slot_loss rh main mN mainPrice mainEnv
  have h₂ : 1-t≤slotPrice N := slot_loss rh aux aN auxPrice auxEnv
  have p₁ := power_loss ht.1 ht.2 N.size
  have h₃ : 1-t^N.size≤(N.size:ℝ)*slotPrice N :=
    p₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  have htail : s*(1-t^N.size)≤1*((N.size:ℝ)*slotPrice N) :=
    mul_le_mul hb.2 h₃ (sub_nonneg.mpr (pow_le_one₀ (n := _) ht.1 ht.2)) zero_le_one
  have h₄ : (1-s)+s*(1-t^N.size)≤slotPrice N+(N.size:ℝ)*slotPrice N := by
    simpa only [one_mul] using add_le_add h₁ htail
  change _≤s*t^N.size
  linarith only [h₄]

theorem geometry (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, 0<envSize (M N) ∧ 0<envSize (height d N) ∧
      (1-((N.size:ℝ)+1)*slotPrice N≤totalLive N) ∧ 1/2≤totalLive N := by
  have auxTop := AuxiliaryFieldGeometry.heightTop d constants.1
  filter_upwards [FifthIncomingPooledBudget.parentDenominatorLower rh,primeMargins,
    auxTop.eventually_ge_atTop 32,auxTop.eventually AuxiliaryFieldGeometry.priceSmall,
    tupleBudget 1 zero_lt_one,timeTop.eventually_ge_atTop (log 2)] with N main mp aux ap error H
  have mh := MainExecutedNormHeight.heightPow N
  have mainN : M N≤N := by
    have h₁ : 1≤mainDegree N := (by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1
    have m0 : 0<M N := (by decide : 0<32).trans_le main.1
    exact (by simpa only [pow_one] using Nat.pow_le_pow_right m0 h₁ : M N≤(M N)^(mainDegree N)).trans mh
  have pos : 0<N := ((by decide : 0<32).trans_le main.1).trans_le mainN
  have auxN := AuxiliaryExecutedHeight.heightLe pos
  have auxEnv : 0<envSize (height d N) :=
    (show (0:ℝ)<(height d N:ℝ)^2/(64*log (height d N:ℝ)) by
      have one : (1:ℝ)<height d N := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le aux)
      exact div_pos (sq_pos_of_pos (zero_lt_one.trans one)) (mul_pos (by norm_num) (log_pos one))).trans_le (envLower rh aux ap)
  have all := total_loss rh main.1 aux mainN auxN mp.2.1 ap main.2.2.1 auxEnv
  have cheap : ((N.size:ℝ)+1)*slotPrice N≤(1/2:ℝ) := by
    simp only [slotPrice,one_mul] at error ⊢
    apply error.trans
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (exp_log (by norm_num : (0:ℝ)<2)).symm.le.trans (exp_le_exp.mpr H)
  exact ⟨main.2.2.1,auxEnv,all,(by linarith only [cheap,all])⟩

theorem from_original {N n m : ℕ} (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (mainEnv : 0<envSize (M N)) (auxEnv : 0<envSize (height d N))
    {a u : ℝ} (ha : 0≤a) (hu : 0≤u) (survival : a≤totalLive N)
    (f : FieldDraw→List FieldDraw→ℝ) (h : u≤PhysicalOriginalEpochLaw.J (n:=n) (m:=m) large sp f) :
    a*u≤J (n:=n) (m:=m) large sp test f := by
  rw [original large sp test correct mainEnv auxEnv]
  exact (mul_le_mul_of_nonneg_right survival hu).trans (mul_le_mul_of_nonneg_left h (ha.trans survival))

end PhysicalRationalEpochRate
