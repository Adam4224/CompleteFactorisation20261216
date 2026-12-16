module

public import MainEarlyExceptionalSquare
public import MainEarlyOriginalEnergy

@[expose] public section

/-! Astra 6.2. Relative squared count on the original field law at each
tag in the first three windows, including rationally deficient pairs. -/
noncomputable section
namespace MainEarlyOriginalMoment
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming MainRoutedSchedule
open MainRoutedOwnNative OriginalMainLocalCount FifthOwnRationalPopulation
open scoped Classical Topology BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

private theorem ratio {z μ m : ℝ} (mp : 0<m) (lower : (7/8:ℝ)*m≤μ) (upper : z≤26*m^2) :
    z/μ^2≤34 := by
  have pp : 0<(7/8:ℝ)*m:=mul_pos (by norm_num) mp
  apply (div_le_iff₀ (sq_pos_of_pos (pp.trans_le lower))).mpr
  have h:=pow_le_pow_left₀ pp.le lower 2
  nlinarith only [upper,h,sq_nonneg m]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ) (win : Fin 5) (p : ℕ),n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) → ∀ A : BaseFamily N n,
    let M:=fieldHeight N
    let f:=fieldForm A
    let σ:=ShortScorePhysicalWidth.sigma N
    let Z:=fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n win p Q r (f Q r) xs).card:ℝ)
    let μ:=fun Q r=>MainRoutedRaw.μ N n win p Q r (f Q r)
    originalMean M (fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs=>(Z Q r xs)^2)/(μ Q r)^2)≤35 := by
  filter_upwards [MainEarlyExceptionalSquare.original rh grh,MainEarlyOriginalEnergy.onGoodSquare rh grh,
    FifthIncomingPooledBudget.parentDenominatorLower rh,timeTop.eventually_ge_atTop 0] with N rare energy env H0
  intro n win p dn early tag rough A M f σ Z μ
  let S:=fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs=>(Z Q r xs)^2)/(μ Q r)^2
  let B:=bad (ShortDescent.angleBins N) (rationalCutoff N) M (sourceWidth N win) p
  let loss:=fun Q r=>if B Q r then S Q r else 0
  have h:=originalMono M S (fun Q r=>34+loss Q r) (fun Q hQ r hr=>by
    by_cases bad : B Q r
    · simp only [loss,if_pos bad];linarith only
    · have hit:=energy n win p Q r dn early tag rough hQ hr bad (A Q hQ r hr)
      simp only [loss,if_neg bad,add_zero]
      change _/(MainRoutedRaw.μ N n win p Q r (f Q r))^2≤34
      change DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs=>((MainRoutedRaw.ordinaryPoints N n win p Q r (f Q r) xs).card:ℝ)^2)/_≤34
      rw [show f Q r=(A Q hQ r hr).form from fieldForm_at _ _ _]
      exact ratio hit.1 hit.2.1 hit.2.2)
  rw [meanAdd,meanConst M env.2.2.1] at h
  have l : originalMean M loss≤exp (-H N):=rare n win p dn early tag rough A
  have e : exp (-H N)≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr H0)
  linarith only [h,l,e]
end MainEarlyOriginalMoment
#print axioms MainEarlyOriginalMoment.original
