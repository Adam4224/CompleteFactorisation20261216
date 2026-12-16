module

public import LateInternalPhysicalGrid
public import MainInternalRationalMoment

@[expose] public section

/-! Astra 6.2. Entire prospective rational law for the true mesh and width of every inner main request. -/
noncomputable section
namespace LateInternalPopulation
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthChildRationalGrid MainInternalRational MainInternalRationalMoment
open NativeLateMainSchedule LateInternalGeometry
open FifthOwnRationalPopulation (timeTop)
open scoped Topology BigOperators Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 2200000
theorem second {j₀ : ℕ} (late : 15≤j₀) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,lower j₀ N≤e → e≤upper j₀ N → (qp : q.Prime) → 2^lower j₀ N≤q → q≤2^e →
    (by letI : Fact q.Prime := ⟨qp⟩
        exact markedMean q (M N) (fun Q r s => (boxCount q (y N) (M N) (width j₀ N e) Q r s)^2)≤
          11*(childReference q (y N) (M N) (width j₀ N e))^2) := by
  obtain ⟨C,C0,energ⟩ := childResidual grh
  filter_upwards [LateInternalProjectionAllowance.allowances late rh C0,LateInternalProjectionPrices.residual late rh,
    LateInternalProjectionPrices.sizes late,LateInternalRational.referenceFloor late rh,baseTop.eventually_ge_atTop 32,
    FifthIncomingPooledBudget.parentDenominatorLower rh,timeTop.eventually_ge_atTop 1] with N allw res gd floor base many h1
  intro e q lo hi qp qlo qhi
  letI : Fact q.Prime := ⟨qp⟩
  obtain ⟨_,_,_,a,b,c,_⟩ := gd e q lo hi qp.pos qhi
  have al := allw e q lo hi qp qlo qhi 1 zero_lt_one (by rw [log_one];linarith only [h1])
  simp only [one_pow,mul_one] at al
  exact finiteOriginal ((by decide : 4≤32).trans (base.trans ((Nat.pow_le_pow_right (by decide) (NativeLateMainIncoming.baseMonotone late N)).trans qlo))) many.1 many.2.2.1
    ((exp_pos _).trans_le (floor e q lo hi qp qlo qhi)) al (energ q _ _ _ ((by decide : 0<32).trans_le many.1) a b c)
    ((res e q lo hi qp qlo qhi).trans (exp_le_one_iff.mpr (by linarith only [h1])))

theorem rationalPrices {j₀ : ℕ} (late : 15≤j₀) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,lower j₀ N≤e → e≤upper j₀ N → (pr : q.Prime) →
    2^lower j₀ N≤q → q≤2^e →
    (by
      letI : Fact q.Prime := ⟨pr⟩
      let V := width j₀ N e
      let m := childReference q (y N) (M N) V
      exact markedMean q (M N) (boxCount q (y N) (M N) V)≤6*m ∧
        markedMean q (M N) (fun Q r s => (boxCount q (y N) (M N) V Q r s)^2)≤11*m^2 ∧
        markedMean q (M N) (LateInternalPhysicalGrid.slopeClose j₀ N e q)≤
          13*(2*(1048577:ℝ)^2+2)*m^2/(ShortDescent.angleBins N:ℝ)) := by
  obtain ⟨_,_,thin⟩ := LateInternalPhysicalGrid.slopes late rh grh
  filter_upwards [second late rh grh,thin,LateInternalRational.referenceFloor late rh,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N second thin floor plenty
  intro e q lo hi pr qlo qhi
  letI : Fact q.Prime := ⟨pr⟩
  let V := width j₀ N e
  let m := childReference q (y N) (M N) V
  let count := boxCount q (y N) (M N) V
  have mp : 0<m := (exp_pos _).trans_le (floor e q lo hi pr qlo qhi)
  have env : 0<envSize (M N) := plenty.2.2.1
  have second' := second e q lo hi pr qlo qhi
  have first : markedMean q (M N) count≤6*m := by
    have c := markedMono q (M N) count (fun Q r s => (1/(2*m))*(count Q r s)^2+m/2)
      (fun Q _ r _ s _ => by
        let x := count Q r s
        change x≤(1/(2*m))*x^2+m/2
        rw [show (1/(2*m))*x^2+m/2=(x^2+m^2)/(2*m) by field_simp [mp.ne']]
        exact (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) mp)).mpr (by nlinarith only [sq_nonneg (x-m)]))
    rw [markedAdd,markedScale] at c
    apply c.trans
    have one := markedConst q (M N) env (half_pos mp).le
    have p := mul_le_mul_of_nonneg_left second' (show 0≤1/(2*m) by positivity)
    have e : (1/(2*m))*(11*m^2)=11*m/2 := by field_simp [mp.ne']
    rw [e] at p
    linarith only [one,p]
  exact ⟨first,second',(thin e q lo hi pr qlo qhi).2.2⟩

end LateInternalPopulation
#print axioms LateInternalPopulation.rationalPrices
