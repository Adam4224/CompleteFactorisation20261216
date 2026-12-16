module

public import SmallFactorStreamedGuarantee
public import BitAdmissible
public import LatePrimitiveOrdinaryRecognition

@[expose] public section

/-! The preliminary caller uses the actual streamed small-part extractor, at
the displayed integer cutoff and with confidence equal to the input size.
The decision to skip the rough continuation is based on a verified divisor. -/
noncomputable section
namespace PrintedSmallFactorPreliminary

open SmallFactorBranch SmallFactorPreparation SmallFactorDispatcher
open PrivateVirtualUniform Filter FairStoppedSuffix FairStoppedSuffix.Reader
open scoped Topology

def cutoff (N : ℕ) : ℕ := 2^FifthWindowCase.topBits N

def confidence (N : ℕ) : ℕ := N.size

def trials (N : ℕ) : ℕ :=
  SmallPart.trials (GuardedCantorRecognition.cutoffBits (cutoff N)) (confidence N)

def wordBits (N : ℕ) : ℕ :=
  SmallFactorStreamedGuarantee.budget N (cutoff N) (confidence N)

theorem trial_count (N : ℕ) :
    trials N = 2^SmallPart.ceilDiv (1001*GuardedCantorRecognition.cutoffBits (cutoff N)) 1000 * N.size :=
  rfl

theorem word_length (N : ℕ) : wordBits N = 16*N.size^2*trials N := by
  unfold wordBits SmallFactorStreamedGuarantee.budget SmallFactorFairTree.bitsPerNode trials
  ring

def stageUnits (N : ℕ) : ℕ :=
  2*N.size*(2^GuardedCantorRecognition.cutoffBits (cutoff N)*trials N)

theorem stage_units (N : ℕ) :
    stageUnits N =
      2*N.size*(2^SmallPart.ceilDiv (2001*GuardedCantorRecognition.cutoffBits (cutoff N)) 1000*N.size) := by
  unfold stageUnits trials confidence
  rw [SmallPart.stageBudget]

def powerFactor {N : ℕ} (w : Power N) : Divisor N :=
  ⟨w.base,w.base_ge,w.base_lt,by
    obtain ⟨m,e⟩ := dvd_pow_self w.base (show w.exponent≠0 by have := w.exponent_ge; omega)
    exact ⟨m,w.eqn.symm.trans e⟩⟩

def firstDivisor (N : ℕ) : SmallPart.Factors → Option (Divisor N)
  | [] => none
  | pe::_ =>
    if h : 1<pe.1 ∧ pe.1<N ∧ pe.1∣N then some ⟨pe.1,h⟩ else none

def run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N) (w : List Bool) :
    Option (Divisor N) :=
  match power N with
  | some v => some (powerFactor v)
  | none =>
    (SmallFactorStreamedGuarantee.output rh grh (cutoff N) (confidence N) N pos w).bind
      (fun fr => firstDivisor N fr.1)

/-- Provided every reported prime comes from the composite, a complete
preliminary report on a nonrough input has a verified first divisor. -/
theorem first_divisor (N y : ℕ) (pos : 0<N) (composite : ¬N.Prime)
    (nonrough : ¬SmallPart.Rough y N) (f : SmallPart.Factors) (r : ℕ)
    (verified : SmallPart.verified y f) (eqn : SmallPart.value f*r=N)
    (rough : SmallPart.Rough y r) : firstDivisor N f ≠ none := by
  cases f with
  | nil =>
    have eq : r=N := by simpa [SmallPart.value] using eqn
    exact (nonrough (eq ▸ rough)).elim
  | cons pe fs =>
    obtain ⟨prime,_,exponent⟩ := verified pe (by simp)
    have eq : pe.1^pe.2*(SmallPart.value fs*r)=N := by
      simpa only [SmallPart.value,Nat.mul_assoc] using eqn
    have dvd : pe.1∣N := eq ▸ dvd_trans (dvd_pow_self _ (ne_of_gt exponent)) (Nat.dvd_mul_right _ _)
    have proper : 1<pe.1 ∧ pe.1<N ∧ pe.1∣N :=
      ⟨by have := prime.1; omega,
        lt_of_le_of_ne (Nat.le_of_dvd pos dvd) (fun e => composite (e ▸ ordinaryPrime prime)),
        dvd⟩
    simp [firstDivisor,proper]

theorem cutoffTop : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [FifthOwnRationalPopulation.mainRanges,
    FifthOwnRationalPopulation.workTop.eventually_ge_atTop (5*(n:ℝ))] with N ranges high
  have ln : Real.log 2≤1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have le : (n:ℝ)≤(FifthWindowCase.topBits N:ℝ) := by
    have r := mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (FifthWindowCase.topBits N))
    linarith only [ranges.1,high,r,(Nat.cast_nonneg n : (0:ℝ)≤n)]
  exact (Nat.le_of_lt (Nat.lt_two_pow_self (n := n))).trans
    (Nat.pow_le_pow_right (by decide) (by exact_mod_cast le))

theorem dyadic_le_printed (b : ℕ) :
    (2*(b:ℝ))/(2^(128*b):ℝ) ≤ 2*(b:ℝ)*Real.exp (-64*(b:ℝ)) := by
  have half : (1/2:ℝ)≤Real.log 2 :=
    (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  have expo : (64:ℝ)*b≤((128*b:ℕ):ℝ)*Real.log 2 := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right half (Nat.cast_nonneg b : (0:ℝ)≤b)]
  have poweq : (2:ℝ)^(128*b:ℕ)=Real.exp (((128*b:ℕ):ℝ)*Real.log 2) := by
    rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [poweq,div_eq_mul_inv,←Real.exp_neg]
  exact mul_le_mul_of_nonneg_left (Real.exp_monotone (by linarith only [expo])) (by positivity)

def miss {N : ℕ} : Option (Divisor N) → ℝ
  | none => 1
  | some _ => 0

theorem inadmissible_nonrough {N : ℕ} (wide : 3≤cutoff N) (no : power N=none)
    (inad : ¬BitInput.admissible N) : ¬SmallPart.Rough (cutoff N) N := by
  intro all
  have rough : MainPrivateGenusLimit.Rough N := fun p hp => all p (checkedPrime hp)
  have two := Nat.prime_two.coprime_iff_not_dvd.mpr (rough 2 Nat.prime_two (by unfold cutoff at wide; omega))
  have three := Nat.prime_three.coprime_iff_not_dvd.mpr (rough 3 Nat.prime_three wide)
  exact inad ⟨(Nat.coprime_mul_iff_right.mpr ⟨two.symm,three.symm⟩ : N.Coprime (2*3)),
    Nat.coprime_two_left.mp two,rough,fun ⟨b,e,bp,ep,eq⟩ => noPower no b e bp ep eq.symm⟩

theorem failure_of_dispatcher (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (price : ProbeTowerCoarseRecognition.DispatcherPrice) :
    ∀ᶠ N : ℕ in atTop, ∀ pos : 0<N, NativeLiteralPrimeTest.test N=false →
      ¬BitInput.admissible N →
      uniform (wordBits N) (fun w => miss (run rh grh N pos w)) ≤
        (2*(N.size:ℝ))/(2^(128*N.size):ℝ) := by
  filter_upwards [cutoffTop.eventually (SmallFactorStreamedGuarantee.all_inputs_of_dispatcher rh grh price),
    cutoffTop.eventually_ge_atTop 3] with N price wide
  intro pos test inad
  cases powers : power N with
  | some v =>
    simp only [run,powers,miss,uniform_const]
    positivity
  | none =>
    have composite : ¬N.Prime := by
      intro hp
      have eq := (NativeLiteralPrimeTest.correct rh grh N).mpr hp
      rw [test] at eq
      contradiction
    have nonrough := inadmissible_nonrough wide powers inad
    apply le_trans _ (price N (confidence N) pos)
    apply FairCursorLaw.uniform_mono
    intro w len
    obtain ⟨f,r,seen,verified,eqn⟩ :=
      SmallFactorStreamedGuarantee.every_word rh grh (cutoff N) (confidence N) N pos w (by
        change wordBits N≤w.length
        omega)
    simp only [run,powers,seen,Option.bind_some]
    by_cases rough : SmallPart.Rough (cutoff N) r
    · have checked := first_divisor N (cutoff N) pos composite nonrough f r verified eqn rough
      cases check : firstDivisor N f with
      | none => exact (checked check).elim
      | some d => simp [miss,indicator,rough]
    · cases firstDivisor N f <;> simp [miss,indicator,rough]

theorem failure (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (stark : LPPStarkGeometry.Proposition42) (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) :
    ∀ᶠ N : ℕ in atTop, ∀ pos : 0<N, NativeLiteralPrimeTest.test N=false →
      ¬BitInput.admissible N → uniform (wordBits N) (fun w => miss (run rh grh N pos w)) ≤
        2*(N.size:ℝ)/(2^(128*N.size):ℝ) :=
  failure_of_dispatcher rh grh (SmallFactorConductorReduction.dispatcher rh stark picard geometry)

theorem printed_failure (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (stark : LPPStarkGeometry.Proposition42) (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) :
    ∀ᶠ N : ℕ in atTop, ∀ pos : 0<N, NativeLiteralPrimeTest.test N=false →
      ¬BitInput.admissible N →
      uniform (wordBits N) (fun w => miss (run rh grh N pos w)) ≤
        2*(N.size:ℝ)*Real.exp (-64*(N.size:ℝ)) :=
  (failure rh grh stark picard geometry).mono fun N h pos test inad =>
    (h pos test inad).trans (dyadic_le_printed N.size)

end PrintedSmallFactorPreliminary
set_option linter.hashCommand false in
#print axioms PrintedSmallFactorPreliminary.printed_failure
