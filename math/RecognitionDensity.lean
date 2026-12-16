module

public import RecognitionEntropy

@[expose] public section

/-! Astra 6.2. The two uniform odd-smooth interval estimates at their
physical radii, with only the Riemann hypothesis on the Riemann zeta function. -/
noncomputable section
namespace RecognitionDensity
open Real Filter Finset RecognitionSchedule RecognitionIntervals
open HasseSmoothCentres PrimeIntervalCount
open scoped Topology Classical

theorem factorPos {V Y : ℝ} (vp : 0<V) (yp : 0<Y) (lg : 0<Real.log V) (two : 2≤length V Y) : 0<factor V Y := by
  have kp : 0<(length V Y:ℝ) := Nat.cast_pos.mpr (by omega)
  have wp : 0<width V Y := mul_pos (one_div_pos.mpr lg) yp
  have bp : 0<centre V Y := div_pos vp kp
  have fp : 0<((length V Y).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact mul_pos fp (pow_pos (div_pos (add_pos bp wp) (by positivity)) _)

theorem centred (rh : RiemannHypothesis) {eps : ℝ} (ep : 0<eps) :
    ∀ᶠ V : ℝ in atTop,∀Y : ℝ,root V≤Y → Y≤(root V)^2 → ∀r : ℝ,Real.exp (-V/3)≤r → r≤1/10 →
      r*Real.exp V*Real.exp (-((1+eps)*(V/Y)*Real.log (V/Y)))≤
        ((integers ⌊Real.exp Y⌋₊ (Real.exp V) r).card:ℝ) := by
  filter_upwards [eventuallyCentred rh,RecognitionEntropy.eventualLoss ep,eventuallySetup] with V bound loss setup
  intro Y yl yu r lo hi
  let D := (1+eps)*(V/Y)*Real.log (V/Y)
  let X := Real.exp V
  let F := factor V Y
  let n := (integers ⌊Real.exp Y⌋₊ X r).card
  have vp : 0<V := by linarith only [setup.1]
  have yp : 0<Y := by linarith only [setup.2.2.1,yl]
  have two := (RecognitionSchedule.setup setup.1 setup.2.1 setup.2.2.1 setup.2.2.2 yl yu).2.1
  have fp := factorPos vp yp (show 0<Real.log V by linarith only [setup.2.1]) two
  have base := mul_le_mul_of_nonneg_right (bound Y yl yu r lo hi) (show 0≤64*V*Real.exp r by positivity)
  have ei : Real.exp (-r)*Real.exp r=1 := by rw [←Real.exp_add,show -r+r=0 by ring,Real.exp_zero]
  have lhs : (r/(64*V)*(X*Real.exp (-r)))*(64*V*Real.exp r)=r*X := by
    calc
      _ = r*X*(Real.exp (-r)*Real.exp r) := by field_simp [vp.ne'] <;> ring
      _ = _ := by rw [ei,mul_one]
  change (r/(64*V)*(X*Real.exp (-r)))*(64*V*Real.exp r)≤(n:ℝ)*F*(64*V*Real.exp r) at base
  rw [lhs] at base
  have upper := mul_le_mul (show 64*V≤8192*V by linarith only [vp])
    (Real.exp_le_exp.mpr (show r≤1 by linarith only [hi])) (Real.exp_pos _).le (by positivity)
  have z : (64*V*Real.exp r)*F≤Real.exp D := (mul_le_mul_of_nonneg_right upper fp.le).trans (loss Y yl yu)
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ (n:ℝ)*F*(64*V*Real.exp r) := base
    _ = (n:ℝ)*((64*V*Real.exp r)*F) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg n)

theorem shifted (rh : RiemannHypothesis) {eps : ℝ} (ep : 0<eps) :
    ∀ᶠ V : ℝ in atTop,∀Y : ℝ,root V≤Y → Y≤(root V)^2 → ∀band : Finset ℕ,
      (∀p∈band,Real.exp V≤(p:ℝ) ∧ (p:ℝ)≤2*Real.exp V) →
      ((band.filter (fun p => ((orders ⌊Real.exp Y⌋₊ p).card:ℝ)<
        Real.sqrt (Real.exp V)*Real.exp (-((1+eps)*(V/Y)*Real.log (V/Y))))).card:ℝ)≤65536*Real.exp (3*V/4) := by
  filter_upwards [eventuallyShifted rh,RecognitionEntropy.eventualLoss ep,eventuallySetup] with V bound loss setup
  intro Y yl yu band place
  let D := (1+eps)*(V/Y)*Real.log (V/Y)
  let X := Real.exp V
  let F := factor V Y
  have xp : 0<X := Real.exp_pos _
  have sp := Real.sqrt_pos.mpr xp
  have vp : 0<V := by linarith only [setup.1]
  have yp : 0<Y := by linarith only [setup.2.2.1,yl]
  have two := (RecognitionSchedule.setup setup.1 setup.2.1 setup.2.2.1 setup.2.2.2 yl yu).2.1
  have fp : 0<F := factorPos vp yp (show 0<Real.log V by linarith only [setup.2.1]) two
  apply le_trans _ (bound Y yl yu band place)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro p h
  obtain ⟨pb,hp⟩ := mem_filter.mp h
  apply mem_filter.mpr ⟨pb,?_⟩
  have gain : 2048*V*F≤Real.exp D := by
    apply le_trans _ (loss Y yl yu)
    apply mul_le_mul_of_nonneg_right _ fp.le
    calc
      2048*V ≤ 8192*V := by linarith only [vp]
      _ ≤ 8192*V*Real.exp 1 := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num))
  have fee := (mul_le_mul_of_nonneg_right gain sp.le)
  have cap : Real.sqrt X*Real.exp (-D)*F≤Real.sqrt X/(2048*V) := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_mul_eq_mul_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith only [fee]
  have act := mul_lt_mul_of_pos_right hp fp
  apply act.trans_le (cap.trans_eq ?_)
  have sq := Real.sq_sqrt xp.le
  change Real.sqrt X/(2048*V)=(1/(16*Real.sqrt X))*X/(16*(8*V))
  field_simp [sp.ne',vp.ne'];linear_combination 2048*sq

end RecognitionDensity
#print axioms RecognitionDensity.centred
#print axioms RecognitionDensity.shifted
