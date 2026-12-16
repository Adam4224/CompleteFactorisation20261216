module

public import MainSourceRareRational
public import OriginalFiniteCoefficientLaw

@[expose] public section

/-! Astra 6.2. The complete contribution of deficient source environments,
using the first moment lower bound on every nonempty rational cell. -/
noncomputable section
namespace MainEarlyExceptionalSquare
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming MainRoutedSchedule
open MainRoutedOwnNative OriginalMainLocalCount MainRoutedOwnCount FifthOwnRationalPopulation
open scoped Classical Topology BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

theorem deterministic {Ω : Type*} (P : FiniteExpectation.Law Ω) (Z : Ω→ℝ)
    {k c : ℝ} (kp : 0<k) (z : ∀x∈P.support,0≤Z x ∧ Z x≤c) (low : k*c≤P.mean Z) :
    P.mean (fun x=>(Z x)^2)/(P.mean Z)^2≤1/k := by
  have mu0:=P.mean_nonneg (fun x hx=>(z x hx).1)
  by_cases flat : P.mean Z=0
  · simp only [flat,zero_pow (by decide : (2:ℕ)≠0),div_zero];positivity
  have mp:=lt_of_le_of_ne mu0 (Ne.symm flat)
  have h:=P.mono (f:=fun x=>(Z x)^2) (g:=fun x=>c*Z x) (fun x hx=>by
    rw [pow_two];exact mul_le_mul_of_nonneg_right (z x hx).2 (z x hx).1)
  rw [P.mean_scale] at h
  apply (div_le_div_iff₀ (sq_pos_of_pos mp) kp).mpr
  have L:=mul_le_mul_of_nonneg_right low mu0
  exact (mul_le_mul_of_nonneg_right h kp.le).trans (by nlinarith only [L])

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ) (win : Fin 5) (p : ℕ),n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) → ∀ A : BaseFamily N n,
    let M:=fieldHeight N
    let V:=sourceWidth N win
    let f:=fieldForm A
    let σ:=ShortScorePhysicalWidth.sigma N
    let Z:=fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n win p Q r (f Q r) xs).card:ℝ)
    let μ:=fun Q r=>MainRoutedRaw.μ N n win p Q r (f Q r)
    let B:=bad (ShortDescent.angleBins N) (rationalCutoff N) M V p
    originalMean M (fun Q r=>if B Q r then DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs=>(Z Q r xs)^2)/(μ Q r)^2 else 0)
      ≤exp (-H N) := by
  let α:=OriginalMainScalarObservation.scalarConstant (1/512)
  have ap : 0<α:=div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num)
  filter_upwards [MainSourceRareRational.original rh 4,MainRoutedOwnCount.trueMean rh grh,
    FifthOwnSeparated.coefficientPrices,timeTop.eventually_ge_atTop (log (1/α)),timeTop.eventually_ge_atTop 0]
    with N rare lower coeff room H0
  intro n win p deg early tag rough A M V f σ Z μ B
  let P:=OriginalFiniteCoefficientLaw.vectors σ N.size coeff.2.2.1 ((by decide : 0<64).trans_le coeff.1) (n+2)
  let k:=α*exp (-(965/1000:ℝ)*H N)
  have kp : 0<k:=mul_pos ap (exp_pos _)
  have per (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) :
      DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs=>(Z Q r xs)^2)/(μ Q r)^2≤1/k := by
    let c:ℝ:=(MainRoutedRaw.rationalPoints N win p Q r).card
    have lo:=lower n win p Q r deg early tag rough hQ hr (A Q hQ r hr)
    have eq : f Q r=(A Q hQ r hr).form:=fieldForm_at _ _ _
    have mn : P.mean (Z Q r)=μ Q r := OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
    have kc : k*c≤P.mean (Z Q r):=by rw [mn];dsimp only [μ];rw [eq];exact lo.1.trans lo.2
    have d:=deterministic P (Z Q r) kp (fun xs _=>⟨Nat.cast_nonneg _,Nat.cast_le.mpr
      (card_le_card (MainRoutedRaw.ordinarySubset _ _ _ _ _ _ _ xs))⟩) kc
    rw [mn,OriginalFiniteCoefficientLaw.original] at d
    exact d
  let ind (Q r : ℕ) : ℝ:=if B Q r then 1 else 0
  have h:=originalMono M _ (fun Q r=>(1/k)*ind Q r) (fun Q hQ r hr=>show
    (if B Q r then DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs=>(Z Q r xs)^2)/(μ Q r)^2 else 0)≤_ by
      by_cases b : B Q r
      · simpa only [b,if_true,ind,mul_one] using per Q hQ r hr
      · simp only [b,if_false,ind,mul_zero,le_refl])
  rw [originalScale] at h
  have exc : originalMean M ind≤exp (-(4*H N)):=(rare win p tag).2.1
  apply h.trans ((mul_le_mul_of_nonneg_left exc (one_div_pos.mpr kp).le).trans _)
  have cap : 1/α≤exp (H N):=(exp_log (one_div_pos.mpr ap)).symm.le.trans (exp_le_exp.mpr room)
  have expand : 1/k=1/α*exp ((965/1000:ℝ)*H N):=by dsimp only [k];rw [neg_mul,exp_neg];field_simp [ap.ne',(exp_pos _).ne']
  rw [expand,mul_assoc,←exp_add]
  apply (mul_le_mul_of_nonneg_right cap (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith only [H0]

end MainEarlyExceptionalSquare
#print axioms MainEarlyExceptionalSquare.original
