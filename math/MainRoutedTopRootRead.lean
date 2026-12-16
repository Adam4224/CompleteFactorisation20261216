module

public import MainRoutedEarlyExcess
public import MainRoutedTopProxy

@[expose] public section

/-! Astra 6.2. On an admitted marked source, identify the positive
two-point numerator before dividing by the actual root probability. -/
noncomputable section
namespace MainRoutedTopRootRead
open Real Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation MainRoutedSchedule MainRoutedEarlyResidual
open OriginalSignedRootTape
open scoped Classical BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4600000

theorem maskedPair {N q n M V P Q r : ℕ} [Fact q.Prime] (j : Fin 5)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (v w : ℕ×ℕ)
    (yp : rationalCutoff N≤P) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (hs : admissible q Q r s)
    (hv : v∈sourcePoints q (rationalCutoff N) M V P Q r s) (hw : w∈sourcePoints q (rationalCutoff N) M V P Q r s)
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) :
    let R:=FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let Y:=ordinaryValue N j q Q r f
    let z:=childCeiling N j
    let u:=originalSampler N large sp
    DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
      (DyadicSearchLaw.completed (R.indicator (fun x=>Y v x*Y w x))) =
    SamplerTransfer.vector u.mean (n+2) (fun xs=>sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s w xs) := by
  intro R Y z u
  rw [←OriginalMainCountAtPrintedStep.nativeMask R _,←originalSamplerTape N large sp]
  apply FifthIncomingDebit.vectorLength
  intro xs len
  have eq:=FifthIncomingDebit.markSupport f s hs len
  by_cases hit : marked Q r f s xs
  · have inside:=eq.mp hit
    change (if PhysicalFiniteSampler.accepts id R xs then _ else 0)=_
    rw [if_pos inside]
    have lv:=MainRoutedEarlyExcess.ordinaryOnMark j f s xs len hit yp hQ hr v hv
    have lw:=MainRoutedEarlyExcess.ordinaryOnMark j f s xs len hit yp hQ hr w hw
    change  PhysicalFiniteSampler.read id (fun x=>Y v x*Y w x) xs=_
    rw [show sourcePointTest q z Q r f s v xs=Y v (PhysicalFiniteSampler.decode (n+2) xs) from lv,
        show sourcePointTest q z Q r f s w xs=Y w (PhysicalFiniteSampler.decode (n+2) xs) from lw]
    rfl
  · have no:=fun h=>hit (eq.mpr h)
    change (if PhysicalFiniteSampler.accepts id R xs then _ else 0)=_
    rw [if_neg no]
    have zero : sourcePointTest q z Q r f s v xs=0 := by
      unfold sourcePointTest
      exact if_neg (fun h=>hit ⟨hs,h.1,h.2.1⟩)
    rw [zero,zero_mul]

theorem conditionalPair {N q n M V P Q r : ℕ} [Fact q.Prime] (j : Fin 5)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (v w : ℕ×ℕ)
    (yp : rationalCutoff N≤P) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (hs : admissible q Q r s)
    (hv : v∈sourcePoints q (rationalCutoff N) M V P Q r s) (hw : w∈sourcePoints q (rationalCutoff N) M V P Q r s)
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (B : ℝ) (bp : 0≤B) :
    let R:=FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let Y:=ordinaryValue N j q Q r f
    let z:=childCeiling N j
    let u:=originalSampler N large sp
    let mass:=finiteMass N.size (ShortScorePhysicalWidth.sigma N) R
    1/(4*(q:ℝ))≤mass →
    SamplerTransfer.vector u.mean (n+2) (fun xs=>sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s w xs)≤B/q →
    finiteMean N.size (ShortScorePhysicalWidth.sigma N) R (fun x=>Y v x*Y w x)≤4*B := by
  intro R Y z u mass lower prior
  have qp : 0<(q:ℝ):=Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have ep : 0<mass := (one_div_pos.mpr (mul_pos (by norm_num) qp)).trans_le lower
  have zz:=maskedPair j f s v w yp hQ hr hs hv hw large sp
  unfold finiteMean
  rw [zz]
  apply (div_le_iff₀ ep).mpr
  exact prior.trans ((by field_simp : B/(q:ℝ)=(4*B)*(1/(4*q))).le.trans
    (mul_le_mul_of_nonneg_left lower (by positivity)))
end MainRoutedTopRootRead
#print axioms MainRoutedTopRootRead.conditionalPair
