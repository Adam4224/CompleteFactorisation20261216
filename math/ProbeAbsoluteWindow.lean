module

public import ProbeExactLOTransfer
public import Batteries.Tactic.OpenPrivate
import all ProbeEffectiveWindow

@[expose] public section

/-! Astra 6.2. Absolute prime ideal estimates at the two actual endpoints.
The comparison keeps the base exceptional contribution whenever the base
zero belongs to the upstairs zero rectangle. -/

noncomputable section
namespace ProbeAbsoluteWindow
open NumberField Finset Real ProbeExactLOTransfer ProbeActualPrimeSums ProbeExceptionalMass
open scoped NumberField Classical BigOperators
open private fact_log_bound from ProbeEffectiveWindow

variable {K : Type*} [Field K] [NumberField K]
set_option linter.hashCommand false

def Endpoints (K : Type*) [Field K] [NumberField K] (c : ℝ) (T : ℕ)
    (β : Option Zero) : Prop :=
  ∀ y ∈ ({ProbePrintedWindow.xNat T, ProbePrintedWindow.xNat T/2} : Finset ℕ),
    |vonMangoldtPrefix (baseTerm (K:=K)) y - ((y : ℝ)-value β y)| ≤ loError c (Module.finrank ℚ K) y

abbrev WindowMass (K : Type*) [Field K] [NumberField K] (T : ℕ) :=
  degreeOne (K:=K) (ProbePrintedWindow.xNat T) baseTerm

theorem absolute {c : ℝ} {T : ℕ} (hc : 0 < c) (hT : 10 ≤ T)
    (β : Option Zero) (src : Endpoints K c T β) :
    |WindowMass K T - (ProbeEffectiveWindow.window T/2-mass β (ProbeEffectiveWindow.window T))| ≤
      ProbePrintedWindow.error c (Module.finrank ℚ K) T := by
  let d:=Module.finrank ℚ K
  let x := ProbePrintedWindow.xNat T
  let X := ProbeEffectiveWindow.window T
  have xp : 0 < x := by dsimp [x, ProbePrintedWindow.xNat]; positivity
  have dp : 0 < d := Module.finrank_pos
  have a := src x (by simp [x])
  have b := src (x/2) (by simp [x])
  have trim := exact_trimming (baseTerm (K:=K)) xp
  have cx : (x : ℝ) = X := ProbePrintedWindow.cast_xNat _
  have hx : ((x/2 : ℕ) : ℝ) = X/2 := ProbePrintedWindow.cast_half_xNat hT
  simp only [loError, cx, hx] at a b trim
  have comparison := ProbePrintedWindow.endpoint_errors hc hT dp (by omega : d ≤ 2*d) a b trim
  have m : (X-value β X) - (X/2-value β (X/2)) = X/2-mass β X := by unfold mass; ring
  rw [m] at comparison
  exact comparison

def CompatibleZeros (T : ℕ) (β γ : Option Zero) : Prop :=
  β = γ ∨ ∀ b, β = some b → 1/(4*(T : ℝ)) ≤ 1-(b : ℝ)

private theorem outsideZeroMass {T d : ℕ} (hT : 10 ≤ T) (dp : 0 < d) (dT : d ≤ T)
    (β : Option Zero) (far : ∀ b, β=some b → 1/(4*(T : ℝ)) ≤ 1-(b : ℝ)) :
    mass β (ProbeEffectiveWindow.window T) ≤
      ProbeEffectiveWindow.window T/(128*(d.factorial : ℝ)) := by
  let X := ProbeEffectiveWindow.window T
  have xp : 0 < X := ProbeEffectiveWindow.window_pos T
  cases β with
  | none => simp only [mass, value, sub_self]; positivity
  | some b =>
    have hb := far b rfl
    have t : (10 : ℝ) ≤ T := by exact_mod_cast hT
    have tp : (0 : ℝ) < T := by linarith only [t]
    have loglo : (T : ℝ)^8/4 ≤ log (X/2) :=
      ProbeEffectiveWindow.log_half_window_lower T hT
    have v0 : (0 : ℝ) ≤ (T : ℝ)^8/4 := by positivity
    have hb0 : (0 : ℝ) ≤ 1/(4*(T : ℝ)) := by positivity
    have lower := mul_le_mul loglo hb hb0 (v0.trans loglo)
    have simpl : ((T : ℝ)^8/4)*(1/(4*(T : ℝ))) = (T : ℝ)^7/16 := by
      field_simp [tp.ne'];ring
    rw [simpl] at lower
    have pow : (32 : ℝ) ≤ (T : ℝ)^5 :=
      (by norm_num : (32 : ℝ) ≤ (10:ℝ)^5).trans (pow_le_pow_left₀ (by norm_num) t _)
    have t2 : (6 : ℝ) ≤ (T : ℝ)^2 := by nlinarith only [t, mul_nonneg (sub_nonneg.mpr t) tp.le]
    have gap : (T : ℝ)^2 + 6 ≤ (T : ℝ)^7/16 := by
      have k := mul_le_mul_of_nonneg_right pow (by positivity : (0 : ℝ) ≤ (T : ℝ)^2)
      have pp : (T : ℝ)^5*(T : ℝ)^2 = (T : ℝ)^7 := by ring
      rw [pp] at k
      linarith only [k,t2]
    have largeExp : (64 : ℝ)*(d.factorial : ℝ) ≤ exp ((T : ℝ)^7/16) := by
      have log64 : log (64 : ℝ) ≤ 6 := by
        rw [show (64 : ℝ) = 2^6 by norm_num, log_pow]
        have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num;linarith only [l2]
      calc
        _ ≤ (64 : ℝ)*exp ((T : ℝ)^2) :=
          mul_le_mul_of_nonneg_left (fact_log_bound dp dT) (by norm_num)
        _ = exp ((T : ℝ)^2+log 64) := by rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 64), mul_comm]
        _ ≤ _ := exp_le_exp.mpr (by linarith only [log64,gap])
    have smallExp : exp (-(log (X/2)*(1-(b : ℝ)))) ≤ 1/(64*(d.factorial : ℝ)) := by
      apply (exp_le_exp.mpr (neg_le_neg lower)).trans
      rw [exp_neg, one_div]
      exact inv_anti₀ (by positivity) largeExp
    apply (mass_upper b xp).trans
    calc
      _ ≤ (X/2)*(1/(64*(d.factorial : ℝ))) := mul_le_mul_of_nonneg_left smallExp (by positivity)
      _ = _ := by ring

private theorem windowError_quarter {T d : ℕ} (dp : 0 < d) (dT : d ≤ T)
    {c : ℝ} (cp : 0 < c) (wide : ProbeEffectiveWindow.threshold (c/2) 8 ≤ T) :
    ProbePrintedWindow.error (c/2) d T ≤ ProbeEffectiveWindow.window T/(256*(d.factorial : ℝ)) := by
  let X := ProbeEffectiveWindow.window T
  let s := log (X/2)
  let a := exp (-(c/2)*sqrt (s/(2*(d : ℝ)))) +
    (d : ℝ)*log X*exp (-log X/2)
  have priced : (d.factorial : ℝ)*8*a ≤ 1/64 :=
    ProbeEffectiveWindow.error_below_margin (by positivity : 0 < c/2) (by norm_num) wide dp dT
  have bound := mul_le_mul_of_nonneg_left priced (ProbeEffectiveWindow.window_pos T).le
  apply (le_div_iff₀ (by positivity : 0 < (256 : ℝ)*(d.factorial : ℝ))).mpr
  change (2*X*a)*(256*(d.factorial : ℝ)) ≤ X
  change X*((d.factorial:ℝ)*8*a)≤X*(1/64) at bound
  calc 2*X*a*(256*(d.factorial:ℝ)) = 64*(X*((d.factorial:ℝ)*8*a)) := by ring
       _ ≤ 64*(X*(1/64)) := mul_le_mul_of_nonneg_left bound (by norm_num)
       _ = X := by ring

private theorem error_base {T d : ℕ} {c : ℝ} (cp : 0 < c) :
    ProbePrintedWindow.error c d T ≤ ProbePrintedWindow.error (c/2) d T := by
  let X := ProbeEffectiveWindow.window T
  have xP:=ProbeEffectiveWindow.window_pos T
  unfold ProbePrintedWindow.error
  refine mul_le_mul_of_nonneg_left (add_le_add_left (exp_le_exp.mpr ?_) _) (by positivity)
  have h := sqrt_nonneg (log (X/2)/(2*(d : ℝ)))
  change -c * sqrt _ ≤ -(c/2) * sqrt (log (X/2)/(2*(d:ℝ)))
  nlinarith only [mul_nonneg cp.le h]

private theorem error_upper {T d : ℕ} (hT : 10 ≤ T) {c : ℝ} (cp : 0 < c) :
    ProbePrintedWindow.error c (2*d) T ≤ 2*ProbePrintedWindow.error (c/2) d T := by
  let X := ProbeEffectiveWindow.window T
  let s := log (X/2)
  have sl : 0 ≤ s := (by positivity : (0 : ℝ) ≤ (T : ℝ)^8/4).trans
    (ProbeEffectiveWindow.log_half_window_lower _ hT)
  have norm : s/(2*((2*d : ℕ) : ℝ)) = (s/(2*(d : ℝ)))/2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have half : sqrt (s/(2*(d : ℝ)))/2 ≤ sqrt (s/(2*((2*d : ℕ) : ℝ))) := by
    rw [norm]
    refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
    have nn : 0≤s/(2*(d:ℝ)) := div_nonneg sl (by positivity)
    rw [sqrt_div nn]
    have hs : sqrt (2:ℝ) ≤ 2 := (sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    have hp : 0<sqrt (2:ℝ) := sqrt_pos.mpr (by norm_num)
    calc sqrt _ = sqrt (s/(2*(d:ℝ)))/sqrt 2 * sqrt 2 := (div_mul_cancel₀ _ hp.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hs (div_nonneg (sqrt_nonneg _) hp.le)
  have first := exp_le_exp.mpr (show -c*sqrt (s/(2*((2*d : ℕ) : ℝ))) ≤
      -(c/2)*sqrt (s/(2*(d : ℝ))) by
    have m := mul_le_mul_of_nonneg_left half cp.le
    linarith only [m])
  have xp : 0≤2*X := mul_nonneg (by norm_num) (ProbeEffectiveWindow.window_pos T).le
  have le := mul_le_mul_of_nonneg_left first xp
  have ex := exp_nonneg (-(c/2)*sqrt (s/(2*(d : ℝ))))
  have exm := mul_nonneg xp ex
  change 2*X*(exp (-c*sqrt (s/(2*((2*d : ℕ) : ℝ))))+
    ((2*d : ℕ) : ℝ)*log X*exp (-log X/2)) ≤
    2*(2*X*(exp (-(c/2)*sqrt (s/(2*(d : ℝ))))+(d : ℝ)*log X*exp (-log X/2)))
  rw [Nat.cast_mul, Nat.cast_ofNat] at le ⊢
  linarith only [le,exm]

end ProbeAbsoluteWindow

set_option linter.hashCommand false in
#print axioms ProbeAbsoluteWindow.absolute
