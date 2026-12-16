module

public import SmoothPerron
public import EulerPrimeShells
public import Mathlib.NumberTheory.LSeries.Dirichlet

@[expose] public section

/-! Astra 6.2. Exact right-line inversion of the actual logarithmic
derivative of a Dirichlet L-series at every real twist and integer cutoff. -/
noncomputable section
namespace MangoldtPerron
open Finset Complex MeasureTheory CharacterPhases SmoothPerron SmoothEulerSeries
open PrimePowerRemoval RoundedPrimePhases
open scoped BigOperators Classical LSeries.notation

def seq {m : ℕ} (χ : Character m) : ℕ→ℂ := ↗χ * ↗ArithmeticFunction.vonMangoldt
def point (t v : ℝ) := PerronRamp.slope 2 v+(t:ℂ)*I
def logDer {m : ℕ} (χ : Character m) (s : ℂ) := -deriv (LSeries ↗χ) s/LSeries ↗χ s

theorem rightRe (t v : ℝ) : (point t v).re=2 := by simp [point,PerronRamp.slopeRe]
theorem rightSeries {m : ℕ} (χ : Character m) (t v : ℝ) :
    HasSum (LSeries.term (seq χ) (point t v)) (logDer χ (point t v)) := by
  have r : 1<(point t v).re := by rw [rightRe];norm_num
  have s : Summable (LSeries.term (seq χ) (point t v)) := χ.LSeriesSummable_twist_vonMangoldt r
  exact Eq.mp (congrArg (HasSum _) (χ.LSeries_twist_vonMangoldt_eq r)) s.hasSum

theorem twisted {m : ℕ} (χ : Character m) (t v : ℝ) {j : ℕ} (jp : 0<j) :
    LSeries.term (seq χ) (point t v) j=mangoldt (-t) j*coefficient χ (PerronRamp.slope 2 v) j := by
  have n₀ : (j:ℂ)≠0 := Nat.cast_ne_zero.mpr jp.ne'
  have waveEq : (j:ℂ)^(-(t:ℂ)*I)=wave (-t*Real.log j) := by
    rw [Complex.cpow_def_of_ne_zero n₀,←Complex.natCast_log]
    unfold wave;push_cast;congr 1;ring
  rw [LSeries.term_of_ne_zero jp.ne',point,div_eq_mul_inv,←Complex.cpow_neg,
    show -(PerronRamp.slope 2 v+(t:ℂ)*I)= -(PerronRamp.slope 2 v)+(-(t:ℂ)*I) by ring,
    Complex.cpow_add _ _ n₀,waveEq]
  change (χ (j:ZMod m)*(ArithmeticFunction.vonMangoldt j:ℂ))*_=(_*wave _)*(χ (j:ZMod m)*_)
  ring

def term {m : ℕ} (χ : Character m) (t X : ℝ) (j : ℕ) (v : ℝ) :=
  LSeries.term (seq χ) (point t v) j*kernel 2 X v

theorem integrableTerm {m : ℕ} (χ : Character m) (t X : ℝ) (j : ℕ) : Integrable (term χ t X j) := by
  rcases Nat.eq_zero_or_pos j with rfl|jp
  · have z : term χ t X 0=fun _ => (0:ℂ) := funext (fun v => by simp [term])
    rw [z];exact integrable_zero _ _ _
  · have eq : term χ t X j=fun v => mangoldt (-t) j*atom χ 2 X j v := by
      funext v;rw [term,twisted χ t v jp,atom,mul_assoc]
    rw [eq]
    exact (atomInt χ (by norm_num) le_rfl X jp).const_mul _

theorem integrated {m : ℕ} (χ : Character m) (t X : ℝ) {j : ℕ} (jp : 0<j) :
    (∫v,term χ t X j v)=(χ (j:ZMod m)*mangoldt (-t) j)*(max (X-Real.log j) 0:ℝ) := by
  have eq : term χ t X j=fun v => mangoldt (-t) j*atom χ 2 X j v := by
    funext v;rw [term,twisted χ t v jp,atom,mul_assoc]
  rw [eq,integral_const_mul,atomIntegral χ (by norm_num) le_rfl X jp];ring

theorem summedNorm {m : ℕ} (χ : Character m) (t X : ℝ) :
    Summable (fun j => ∫ v,‖term χ t X j v‖) := by
  have s : Summable (LSeries.term (seq χ) 2) := χ.LSeriesSummable_twist_vonMangoldt (by norm_num)
  let d := fun v => Real.exp (2*X)*‖PerronRamp.frequency 2 v‖
  apply (s.norm.mul_right (∫v,d v)).congr
  intro j
  rw [←integral_const_mul];apply integral_congr_ae;apply Filter.Eventually.of_forall;intro v
  simp only [term,norm_mul,kernel,LSeries.norm_term_eq,rightRe,Complex.re_ofNat,
    Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,PerronRamp.slopeRe,d]

theorem sharp {m : ℕ} (χ : Character m) (t : ℝ) {n : ℕ} (np : 0<n) :
    (∫v,logDer χ (point t v)*(kernel 2 (Real.log ((n+1:ℕ):ℝ)) v-kernel 2 (Real.log (n:ℝ)) v))=
    EulerPrimeShells.mangoldtPrefix χ t n*(increment n:ℂ) := by
  let a := Real.log ((n+1:ℕ):ℝ)
  let b := Real.log (n:ℝ)
  let f := fun (j : ℕ) (v : ℝ) => term χ t a j v-term χ t b j v
  have fi (j) : Integrable (f j) := (integrableTerm χ t a j).sub (integrableTerm χ t b j)
  have su : Summable (fun j => ∫v,‖f j v‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ ((summedNorm χ t a).add (summedNorm χ t b))
    intro j
    change _≤(∫v,‖term χ t a j v‖)+(∫v,‖term χ t b j v‖)
    rw [←integral_add (integrableTerm χ t a j).norm (integrableTerm χ t b j).norm]
    exact integral_mono (fi j).norm ((integrableTerm χ t a j).norm.add (integrableTerm χ t b j).norm) (fun v => norm_sub_le _ _)
  have per (v) : (∑'j,f j v)=logDer χ (point t v)*(kernel 2 a v-kernel 2 b v) := by
    exact ((rightSeries χ t v).mul_right (kernel 2 a v-kernel 2 b v)).congr_fun (fun j => by dsimp [f,term];ring) |>.tsum_eq
  have exactTerm (j) : (∫v,f j v)=if j∈Icc 1 n then χ (j:ZMod m)*mangoldt (-t) j*(increment n:ℂ) else 0 := by
    rcases Nat.eq_zero_or_pos j with rfl|jp
    · simp [f,term]
    dsimp only [f];rw [integral_sub (integrableTerm χ t a j) (integrableTerm χ t b j),integrated χ t a jp,
      integrated χ t b jp,←mul_sub,←Complex.ofReal_sub]
    change _*(↑(SmoothEulerSeries.ramp (a-Real.log j)-SmoothEulerSeries.ramp (b-Real.log j)):ℂ)=_
    rw [integerRamp np jp]
    simp only [mem_Icc, Nat.succ_le_of_lt jp,true_and];split <;> simp
  have all := (hasSum_integral_of_summable_integral_norm fi su).tsum_eq
  simp_rw [exactTerm,per] at all
  rw [←all,tsum_eq_sum (s:=Icc 1 n) (fun j hj => if_neg hj),EulerPrimeShells.mangoldtPrefix,partialSum,sum_mul]
  exact sum_congr rfl (fun j hj => if_pos hj)

end MangoldtPerron
#print axioms MangoldtPerron.rightSeries
#print axioms MangoldtPerron.sharp
