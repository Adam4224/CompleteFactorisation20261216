module

public import SmoothEulerSeries
public import PerronRamp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Astra 6.2. An absolutely convergent exact inversion of the sharp
character sum over genuine smooth positive integers. -/
noncomputable section
namespace SmoothPerron
open MeasureTheory Finset Complex CharacterPhases SmoothEulerSeries
open PerronRamp (frequency)
open scoped BigOperators Classical

def oscillation (t z : ℝ) : ℂ := Complex.exp ((↑(2*Real.pi*(t*z)):ℂ)*I)
def kernel (σ X t : ℝ) := Complex.exp (PerronRamp.slope σ t*(X:ℂ))*frequency σ t
def atom {m : ℕ} (χ : Character m) (σ X : ℝ) (j : ℕ) (t : ℝ) := coefficient χ (PerronRamp.slope σ t) j*kernel σ X t

theorem expanded {m : ℕ} (χ : Character m) (σ X : ℝ) {j : ℕ} (jp : 0<j) (t : ℝ) :
    atom χ σ X j t=(χ (j:ZMod m)*((Real.exp (σ*(X-Real.log j)):ℝ):ℂ))*
      (oscillation t (X-Real.log j)*frequency σ t) := by
  dsimp only [atom,coefficient,MonoidHom.coe_mk,OneHom.coe_mk,kernel,oscillation]
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr jp.ne')]
  let u := Complex.log (j:ℂ) * (-PerronRamp.slope σ t)
  let v := PerronRamp.slope σ t * (X:ℂ)
  have exponents : u + v = (↑(σ * (X - Real.log j)) : ℂ) +
      (↑(2 * Real.pi * (t * (X - Real.log j))) : ℂ) * I := by
    dsimp only [u,v]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg j)]
    unfold PerronRamp.slope
    push_cast
    ring
  let a : ℂ := χ (j:ZMod m)
  let b : ℂ := frequency σ t
  let c : ℂ := (Real.exp (σ*(X-Real.log j)) : ℝ)
  let w : ℂ := (↑(2 * Real.pi * (t * (X - Real.log j))) : ℂ) * I
  have powers : Complex.exp u * Complex.exp v = c * Complex.exp w := by
    rw [← Complex.exp_add,exponents,Complex.exp_add,← Complex.ofReal_exp]
  have regroup (x y z w : ℂ) : (x*y)*(z*w) = (x*(y*z))*w := by
    simp only [mul_assoc]
  change (a * Complex.exp u) * (Complex.exp v * b) = (a * c) * (Complex.exp w * b)
  exact (regroup a _ _ b).trans ((congrArg (fun q : ℂ => (a*q)*b) powers).trans
    (regroup a _ _ b).symm)

theorem oscNorm (t z : ℝ) : ‖oscillation t z‖=1 := Complex.norm_exp_ofReal_mul_I _

private theorem cancelRamp (a : ℂ) (σ z : ℝ) :
    (a * (Real.exp (σ*z):ℝ)) * PerronRamp.ramp σ z = a * (max z 0:ℝ) := by
  rw [PerronRamp.ramp, PerronRamp.decay, Complex.ofReal_exp, Complex.ofReal_mul,
    neg_mul, Complex.exp_neg]
  let d := Complex.exp ((σ:ℂ) * (z:ℂ))
  have hd : d ≠ 0 := Complex.exp_ne_zero _
  change (a * d) * ((max z 0:ℝ) * d⁻¹) = _
  calc
    _ = (a * (max z 0:ℝ)) * (d * d⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hd, mul_one]

private theorem inverseOscillation {σ : ℝ} (sp : 0<σ) (so : σ≤2) (z : ℝ) :
    (∫ t, oscillation t z * frequency σ t) = PerronRamp.ramp σ z := by
  simpa only [oscillation, Real.inner_apply] using PerronRamp.inverse sp so z

theorem atomIntegral {m : ℕ} (χ : Character m) {σ : ℝ} (sp : 0<σ) (so : σ≤2) (X : ℝ)
    {j : ℕ} (jp : 0<j) : (∫ t,atom χ σ X j t)=χ (j:ZMod m)*((max (X-Real.log j) 0:ℝ):ℂ) := by
  let z := X-Real.log j
  let a : ℂ := χ (j:ZMod m)
  let v : ℂ := (Real.exp (σ*z):ℝ)
  let f : ℝ → ℂ := fun t => oscillation t z * frequency σ t
  have inverse : (∫ t, f t) = PerronRamp.ramp σ z := inverseOscillation sp so z
  calc
    (∫ t,atom χ σ X j t) = ∫ t,(a*v)*f t :=
      integral_congr_ae (Filter.Eventually.of_forall (expanded χ σ X jp))
    _ = (a*v)*(∫ t,f t) := integral_const_mul (a*v) f
    _ = (a*v)*PerronRamp.ramp σ z := congrArg ((a*v) * ·) inverse
    _ = _ := cancelRamp a σ z

theorem atomNorm {m : ℕ} (χ : Character m) (σ X : ℝ) {j : ℕ} (jp : 0<j) (t : ℝ) :
    ‖atom χ σ X j t‖=(‖χ (j:ZMod m)‖*(j:ℝ)^(-σ))*(Real.exp (σ*X)*‖frequency σ t‖) := by
  rw [atom,norm_mul,normCoefficient χ _ jp,PerronRamp.slopeRe,kernel,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,PerronRamp.slopeRe]

theorem atomInt {m : ℕ} (χ : Character m) {σ : ℝ} (sp : 0<σ) (so : σ≤2) (X : ℝ)
    {j : ℕ} (jp : 0<j) : Integrable (atom χ σ X j) := by
  have sc : Continuous (PerronRamp.slope σ) := by unfold PerronRamp.slope;fun_prop
  have fc := (sc.pow 2).inv₀ (fun t => pow_ne_zero _ (PerronRamp.nonzero (by rwa [PerronRamp.slopeRe] : 0<(PerronRamp.slope σ t).re)))
  change Continuous (frequency σ) at fc
  have cc : Continuous (atom χ σ X j) := by
    rw [show atom χ σ X j=fun t => (χ (j:ZMod m)*(Real.exp (σ*(X-Real.log j)):ℂ))*
      (oscillation t (X-Real.log j)*frequency σ t) from funext (expanded χ σ X jp)]
    unfold oscillation;fun_prop
  apply (((PerronRamp.freqIntegrable sp so).norm.const_mul (Real.exp (σ*X))).const_mul
    (‖χ (j:ZMod m)‖*(j:ℝ)^(-σ))).mono' cc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => (atomNorm χ σ X jp t).le)

theorem sumIntegrals {m : ℕ} (χ : Character m) (y : ℕ) {σ : ℝ} (sp : 0<σ) (X : ℝ) :
    Summable (fun j : (y+1).smoothNumbers => ∫ t,‖atom χ σ X j t‖) := by
  have pos (j : (y+1).smoothNumbers) := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers j.property)
  simp_rw [fun j : (y+1).smoothNumbers => atomNorm χ σ X (pos j),integral_const_mul]
  exact (absolute χ y sp).mul_right _

theorem prefixSum {m : ℕ} (χ : Character m) (y n : ℕ) (h : ℝ) :
    (∑' j : (y+1).smoothNumbers,if (j:ℕ)≤n then χ ((j:ℕ):ZMod m)*(h:ℂ) else 0)=
    DividedCharacters.interval χ y 0 n*(h:ℂ) := by
  rw [tsum_subtype (Nat.smoothNumbers (y+1)) (fun j : ℕ => if j≤n then χ (j:ZMod m)*(h:ℂ) else 0)]
  rw [tsum_eq_sum (s := Ioc 0 n) (fun j hj => ?_)]
  · rw [DividedCharacters.interval,sum_mul]
    apply sum_congr rfl
    intro j hj
    by_cases a : SmoothIntervals.smooth y j
    · simp [Set.indicator_of_mem a,a,(mem_Ioc.mp hj).2]
    · simp [Set.indicator_of_notMem a,a]
  · by_cases a : j∈(y+1).smoothNumbers
    · have pos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers a)
      simp [Set.indicator_of_mem a,show ¬j≤n from fun le => hj (mem_Ioc.mpr ⟨pos,le⟩)]
    · exact Set.indicator_of_notMem a _

theorem sharp {m : ℕ} (χ : Character m) (y : ℕ) {n : ℕ} (np : 0<n)
    {σ : ℝ} (sp : 0<σ) (so : σ≤2) :
    (∫ t, product χ y (PerronRamp.slope σ t)*
      (kernel σ (Real.log ((n+1:ℕ):ℝ)) t-kernel σ (Real.log (n:ℝ)) t))=
    DividedCharacters.interval χ y 0 n*(increment n:ℂ) := by
  let a := Real.log ((n+1:ℕ):ℝ)
  let b := Real.log (n:ℝ)
  let F := fun (j : (y+1).smoothNumbers) (t : ℝ) => atom χ σ a j t-atom χ σ b j t
  have pos (j : (y+1).smoothNumbers) := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers j.property)
  have fi (j) : Integrable (F j) := (atomInt χ sp so a (pos j)).sub (atomInt χ sp so b (pos j))
  have sum : Summable (fun j => ∫ t,‖F j t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((sumIntegrals χ y sp a).add (sumIntegrals χ y sp b))
    intro j
    change _ ≤ (∫ t,‖atom χ σ a j t‖)+(∫ t,‖atom χ σ b j t‖)
    rw [←integral_add (atomInt χ sp so a (pos j)).norm (atomInt χ sp so b (pos j)).norm]
    exact integral_mono (fi j).norm ((atomInt χ sp so a (pos j)).norm.add (atomInt χ sp so b (pos j)).norm)
      (fun t => norm_sub_le _ _)
  have point (t : ℝ) : (∑'j,F j t)=product χ y (PerronRamp.slope σ t)*(kernel σ a t-kernel σ b t) := by
    have eq := (series χ y (s := PerronRamp.slope σ t) (by rwa [PerronRamp.slopeRe])).2.mul_right (kernel σ a t-kernel σ b t)
    exact (eq.congr_fun (fun j => by dsimp [F,atom];ring)).tsum_eq
  have term (j : (y+1).smoothNumbers) : (∫ t,F j t)=
      if (j:ℕ)≤n then χ ((j:ℕ):ZMod m)*(increment n:ℂ) else 0 := by
    dsimp only [F]
    rw [integral_sub (atomInt χ sp so a (pos j)) (atomInt χ sp so b (pos j)),
      atomIntegral χ sp so a (pos j),atomIntegral χ sp so b (pos j),←mul_sub,←Complex.ofReal_sub]
    change χ _*(↑(SmoothEulerSeries.ramp (a-Real.log (j:ℕ))-SmoothEulerSeries.ramp (b-Real.log (j:ℕ))):ℂ)=_
    rw [integerRamp np (pos j)]
    split <;> simp
  have full := (hasSum_integral_of_summable_integral_norm fi sum).tsum_eq
  simp_rw [point,term] at full
  exact full.symm.trans (prefixSum χ y n _)

end SmoothPerron
#print axioms SmoothPerron.atomIntegral
#print axioms SmoothPerron.sharp
