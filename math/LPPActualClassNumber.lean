module

public import LPPActualIndexData
public import LPPActualConductor
public import LPPGeometryTransfer
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section

/-! Astra 6.2. Reduce the normalized genus-two class bound to its exact
maximal-field, relative-unit conductor, and Picard-formula inputs.
All constants and square-root index factors use the actual rings. -/
noncomputable section
namespace LPPActualClassNumber
open NumberField LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceField LPPCMMajorOrder LPPCMCoefficients LPPActualIndexData
open LPPPrintedFibres LPPActualConductor LPPPicardQuintics
open scoped Polynomial
open NumberField.Units.dirichletUnitTheorem
set_option maxHeartbeats 11500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1300000
set_option synthInstance.maxSize 250

def places (K : Type*) [Field K] [NumberField K] :
    {w : InfinitePlace K // w≠w₀} ≃ Fin (Units.rank K) := by
  classical
  exact Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Units.rank])

/-- The regulator is the absolute determinant of the weighted logarithms
of an actual fundamental system of maximal-order units, omitting one
infinite place as usual. -/
def regulator (K : Type*) [Field K] [NumberField K] : ℝ :=
  |Matrix.det ((fun i j : Fin (Units.rank K)=>
    (Units.logEmbedding K (Additive.ofMul (Units.fundSystem K j))) ((places K).symm i)) :
    Matrix (Fin (Units.rank K)) (Fin (Units.rank K)) ℝ)|

def maximalInvariant (K : Type*) [Field K] [NumberField K] : ℝ :=
  (classNumber K:ℝ)*regulator K/(Units.torsionOrder K:ℝ)

def actualRatio {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ := by
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  exact maximalInvariant (QuarticField p a b)/maximalInvariant (TraceOrder a b)

def actualFraction {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ := by
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  exact (LPPFiniteRingRank.fraction (ConductorAlgebra R)*LPPFiniteRingRank.fraction (realResidues R))/
    (LPPFiniteRingRank.fraction (realIntegers R)*LPPFiniteRingRank.fraction (fullResidues R))

def logIndex {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ :=
  Real.log (Real.log (max ((actual R).radical:ℝ) 6000))

def logDisc {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ :=
  Real.log (realDisc a b R.regular:ℝ)*Real.log (fullDisc R:ℝ)

def sqrtRatio {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ :=
  Real.sqrt (fullDisc R:ℝ)/Real.sqrt (realDisc a b R.regular:ℝ)

def indexRatio {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ :=
  (fullIndex R:ℝ)/(realIndex a b R.regular:ℝ)

/-- LPP II Proposition 4.2 at degree four, with the two actual fields
and their maximal-order normalized class number and regulator. -/
def StarkInput : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b) (_ : ¬∃ d : ℤ,d^2=deltaTwo p a b),
    sqrtRatio R/((21.243*4.270*5:ℝ)*logDisc R)≤actualRatio R

/-- The precise multiplicative part of LPP II Lemma 6.4, applied to the
actual four finite rings of its conductor diagram. -/
def ConductorInput : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b),
    1/(5*(logIndex R)^2)≤actualFraction R

/-- The lower bound in LPP II Lemma 6.3 after dropping the positive
integer cokernel factor. Root-of-unity normalization is already in mass. -/
def PicardFormulaInput : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b),
    (actualRatio R*(indexRatio R*actualFraction R))/4 ≤ mass R

theorem sqrtIdentity {p : ℕ} {a b : ℤ} (R : Regular p a b) :
    sqrtRatio R * indexRatio R = discriminantScale p a b := by
  let D := actual R
  let d₁ : ℝ := deltaOne a b
  let d₂ : ℝ := deltaTwo p a b
  let n : ℝ := fullIndex R
  let m : ℝ := realIndex a b R.regular
  let D₁ : ℝ := realDisc a b R.regular
  let D₂ : ℝ := fullDisc R
  have box := LPPRawDiscriminantMax.actual R.large R.box
  have dp₁ : 0<d₁ := box.1
  have dp₂ : 0<d₂ := box.2.2.1
  have n0 : 0<n := Nat.cast_pos.mpr (fullIndex_pos R)
  have m0 : 0<m := Nat.cast_pos.mpr (realIndex_pos a b R.regular)
  have Dp₁ : 0<D₁ := Nat.cast_pos.mpr (by have h:=D.deltaReal_gt_one; change 0<D.deltaReal;omega)
  have Dp₂ : 0<D₂ := Nat.cast_pos.mpr (by have h:=D.deltaK_gt_one; change 0<D.deltaK;omega)
  have sq₁ : (m*Real.sqrt D₁)^2=(Real.sqrt d₁)^2 := by
    rw [mul_pow,Real.sq_sqrt Dp₁.le,Real.sq_sqrt dp₁.le]
    exact D.real_discriminant
  have e₁ : m*Real.sqrt D₁=Real.sqrt d₁ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq₁ with h|h
    · exact h
    · have p : 0<m*Real.sqrt D₁ := mul_pos m0 (Real.sqrt_pos.mpr Dp₁)
      have q := Real.sqrt_nonneg d₁
      linarith only [p,q,h]
  have sq₂ : (n*Real.sqrt D₂)^2=(d₁*Real.sqrt d₂)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt Dp₂.le,Real.sq_sqrt dp₂.le]
    exact D.full_discriminant
  have e₂ : n*Real.sqrt D₂=d₁*Real.sqrt d₂ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq₂ with h|h
    · exact h
    · have p : 0<n*Real.sqrt D₂ := mul_pos n0 (Real.sqrt_pos.mpr Dp₂)
      have q := mul_nonneg dp₁.le (Real.sqrt_nonneg d₂)
      linarith only [p,q,h]
  change (Real.sqrt D₂/Real.sqrt D₁)*(n/m)=Real.sqrt d₁*Real.sqrt d₂
  rw [div_mul_div_comm,mul_comm (Real.sqrt D₂) n,mul_comm (Real.sqrt D₁) m,e₁,e₂]
  have root := Real.sqrt_pos.mpr dp₁
  apply (div_eq_iff root.ne').mpr
  nth_rw 1 [←Real.sq_sqrt dp₁.le]
  ring

theorem orderClassNumber (stark : StarkInput) (conductor : ConductorInput)
    (picard : PicardFormulaInput) : OrderClassNumberInput := by
  intro p a b R reg
  let D := actual R
  let X := logIndex R
  let L := Real.log (D.deltaReal:ℝ)
  let M := Real.log (D.deltaK:ℝ)
  have lp : 0<L := Real.log_pos (by exact_mod_cast D.deltaReal_gt_one)
  have mp : 0<M := Real.log_pos (by exact_mod_cast D.deltaK_gt_one)
  have xp : 0<X := by
    have h : (6000:ℝ)≤max ((D.radical:ℕ):ℝ) 6000 := le_max_right _ _
    have h' : Real.exp 1<max ((D.radical:ℕ):ℝ) 6000 :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286:ℝ)<6000)).trans_le h
    exact Real.log_pos ((Real.lt_log_iff_exp_lt (by linarith only [h])).mpr h')
  have ir : 0 ≤ indexRatio R := by unfold indexRatio; positivity
  have sr : 0≤sqrtRatio R := by unfold sqrtRatio; positivity
  have an := stark p a b R reg
  change sqrtRatio R/((21.243*4.270*5:ℝ)*(L*M)) ≤ actualRatio R at an
  have cond := conductor p a b R
  change 1/(5*X^2)≤actualFraction R at cond
  have t₁ : 0 ≤ sqrtRatio R/((21.243*4.270*5:ℝ)*(L*M)) :=
    div_nonneg sr (by positivity)
  have t₂ : 0 ≤ indexRatio R*(1/(5*X^2)) := mul_nonneg ir (by positivity)
  have t₃ := mul_le_mul an (mul_le_mul_of_nonneg_left cond ir) t₂ (t₁.trans an)
  have comp := (div_le_div_of_nonneg_right t₃ (by norm_num : (0:ℝ)≤4)).trans (picard p a b R)
  have eh : ((sqrtRatio R/((21.243*4.270*5:ℝ)*(L*M)))*(indexRatio R*(1/(5*X^2))))/4=
      discriminantScale p a b/((4*21.243*4.270*5*5:ℝ)*X^2*L*M) := by
    rw [←sqrtIdentity R]
    field_simp [lp.ne',mp.ne',xp.ne'] <;> ring_nf <;> norm_num
  rw [eh] at comp
  have c : (4*21.243*4.270*5*5:ℝ) ≤ 10000 := by norm_num
  have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right c (sq_nonneg X)) lp.le) mp.le
  have pos : 0<(4*21.243*4.270*5*5:ℝ)*X^2*L*M := by positivity
  exact ⟨D,(div_le_div_of_nonneg_left (by unfold discriminantScale;positivity) pos le).trans comp⟩

theorem published (stark : StarkInput) (conductor : ConductorInput) (picard : PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) : GuardedCantorRecognition.PublishedFibres :=
  LPPGeometryTransfer.published_via_charts (orderClassNumber stark conductor picard) geometry

end LPPActualClassNumber

set_option linter.hashCommand false in
#print axioms LPPActualClassNumber.orderClassNumber
set_option linter.hashCommand false in
#print axioms LPPActualClassNumber.published
