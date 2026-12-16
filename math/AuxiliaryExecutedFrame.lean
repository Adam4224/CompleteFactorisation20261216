module

public import AuxiliaryExecutedArguments
public import AuxiliaryExecutedGatePrice
public import RoutedSourceTransactionBounds

@[expose] public section

/-! Astra 6.2. One actual auxiliary frame uses the two all-input reports
and runs the verified child list, using the checked source transaction
to keep the same consumed rank and reports through the three counters. -/
noncomputable section
namespace AuxiliaryExecutedFrame
open Finset FifthPrintedStoppedSource AuxiliaryPrintedProfile AuxiliaryPrintedScales
open FifthIncoming (tagNumerators)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word Atom)
open MainInternalDepthFirst (budgetScale)
open FifthChildRationalPopulation (rawBox)
open FifthPrintedGateWiring (Report accepts rawChecks)
open AuxiliaryExecutedArguments
open AuxiliaryExecutedGatePrice (Coins)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

inductive Mode
  | source (p : ℕ)
  | internal (q : ℕ) (s : ZMod q)

def Mode.tag : Mode→ℕ
  | .source p => p
  | .internal _ _ => 1

def Mode.parent : Mode→ℕ
  | .source _ => 1
  | .internal q _ => q

def Mode.prime : Mode→ℕ
  | .source p => p
  | .internal q _ => q

def Mode.valid (m : Mode) (y : ℕ) :=
  m.prime.Prime ∧ y<m.prime

def Mode.domain (M V Q r : ℕ) : Mode→Finset Point
  | .source p => rawBox p M V Q r ((r:ZMod p)*(Q:ZMod p)⁻¹)
  | .internal q s => rawBox q M V Q r s

def Mode.rationalSet (y M V Q r : ℕ) : Mode→Finset Point
  | .source p => AuxiliaryTaggedPoints.points 1 p y M V Q r 0
  | .internal q s => AuxiliaryTaggedPoints.points q 1 y M V Q r s

def Mode.ordinarySet {n : ℕ} (F : FieldIncidences.Form n)
    (Y y M V Q r : ℕ) : Mode→Finset Point
  | .source p => FieldIncidences.candidates F (AuxiliaryActualIncidence.carrier p y M V Q r) Y 1 0
  | .internal q s => FieldIncidences.candidates F (AuxiliaryActualIncidence.carrier 1 y M V Q r) Y q s.val

def baseCap (N : ℕ) := alphabet mainD a N
def width (R : Row) (N : ℕ) := alphabet d (value R.width) N

theorem exponentCutoff (R : Row) (N : ℕ) : 2^AuxiliaryDividedAnchors.exponent R N=childCap R N := rfl

theorem rationalSupport (m : Mode) {y M V Q r : ℕ} (valid : m.valid y) (positive : 0<r)
    {v : Point} (hv : v∈m.domain M V Q r) (raw : rawChecks v) {fs : SmallPart.Factors}
    (paid : accepts y (rational m.tag Q r v) fs) : v∈m.rationalSet y M V Q r := by
  cases m with
  | source p => exact sourceRational valid.1 positive hv raw paid
  | internal q s => exact internalRational valid.1 valid.2 positive hv raw paid

theorem algebraicSupport {n : ℕ} (m : Mode) (F : FieldIncidences.Form n) {Y y M V Q r : ℕ}
    (valid : m.valid y) {v : Point} (hv : v∈m.rationalSet y M V Q r) {fs : SmallPart.Factors}
    (paid : accepts Y (algebraic m.parent F v) fs) : v∈m.ordinarySet F Y y M V Q r := by
  cases m with
  | source p => exact sourceAlgebraic hv paid
  | internal q s =>
    letI : Fact q.Prime := ⟨valid.1⟩
    exact internalAlgebraic hv paid

theorem rationalSmooth (m : Mode) {y M V Q r : ℕ} {v : Point}
    (hv : v∈m.rationalSet y M V Q r) : SmoothIntervals.smooth y (rational m.tag Q r v) := by
  have base {q p : ℕ} (s : ZMod q) (hv : v∈AuxiliaryTaggedPoints.points q p y M V Q r s) :
      SmoothIntervals.smooth y (rational p Q r v) := by
    obtain ⟨_,hk,eq,_⟩ := mem_filter.mp hv
    have h : height Q r v=p*PhysicalRationalHistogram.numerator Q r p v := by
      unfold AuxiliaryExecutedArguments.height
      rw [←eq,Nat.add_sub_cancel_left]
    have dv : p∣height Q r v := h.symm ▸ dvd_mul_right _ _
    rw [rational,if_pos dv]
    exact (mem_filter.mp hk).2.1
  cases m with
  | source p => exact base 0 hv
  | internal q s => exact base s hv

theorem algebraicSmooth {n : ℕ} (m : Mode) (F : FieldIncidences.Form n) {Y y M V Q r : ℕ}
    {v : Point} (hv : v∈m.ordinarySet F Y y M V Q r) :
    SmoothIntervals.smooth Y (algebraic m.parent F v) := by
  have base {q s : ℕ} {D : Finset Point} (hv : v∈FieldIncidences.candidates F D Y q s) :
      SmoothIntervals.smooth Y (algebraic q F v) := by
    obtain ⟨par,_⟩ := mem_filter.mp hv
    obtain ⟨_,_,div,smooth⟩ := mem_filter.mp par
    simpa only [algebraic,if_pos div] using smooth
  cases m with
  | source p => exact base hv
  | internal q s => exact base hv

theorem rawOfRational (m : Mode) {y M V Q r : ℕ} (valid : m.valid y)
    (hQ : Q∈FifthIncoming.fieldPrimes M) (hr : r∈FifthIncoming.offsets M)
    {v : Point} (hv : v∈m.rationalSet y M V Q r) : rawChecks v := by
  have base {q p : ℕ} (s : ZMod q) (pp : 0<p)
      (hv : v∈AuxiliaryTaggedPoints.points q p y M V Q r s) : rawChecks v := by
    obtain ⟨d,_,_,_,_,cop,_⟩ :=
      mem_filter.mp (AuxiliaryTaggedPoints.physical s pp hQ hr hv)
    exact ⟨(FifthIncoming.denominatorData (mem_product.mp d).2).1,cop⟩
  cases m with
  | source p => exact base 0 valid.1.pos hv
  | internal q s => exact base s (by decide) hv

def dispatchChild {N : ℕ} {C : Type}
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word) (v : Point) :
    Unit→ℕ→C→Unit×Outcome N Word :=
  fun _ q bits => ((),descend q (FifthSourceIncidence.pointSlope q v) bits)

def code (N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) (D : Finset Point)
    {n : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ) {C : Type}
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word) :
    RoutedSourceTransaction.Code N m.prime (baseCap N) (childCap R N) D
      (rational m.tag Q r) (algebraic m.parent F) Unit (Coins N (baseCap N))
      (Coins N (childCap R N)) (Tape C (N.size+1)) where
  rational _ v g := AuxiliaryExecutedGatePrice.report N (baseCap N) (rational m.tag Q r v) g
  algebraic _ v _ g := AuxiliaryExecutedGatePrice.report N (childCap R N) (algebraic m.parent F v) g
  resume _ _ := ()
  cont _ v _ _ alg bits := MainInternalChildLoop.run (dispatchChild descend v) (N.size+1)
    (ordered (baseCap N) fieldBad alg.factors) bits ()

/-- Keep the dependent tape index symbolic until the input is known. Otherwise
reducing the tape type can force evaluation of the rational ceiling. -/
def tapeInverse : ℕ → ℕ
  | 0 => AuxiliaryStoppedQuota.inverse 0
  | n+1 => AuxiliaryStoppedQuota.inverse (n+1)

theorem tapeInverse_eq (N : ℕ) : tapeInverse N = AuxiliaryStoppedQuota.inverse N := by
  cases N <;> rfl

abbrev FrameTape (N : ℕ) (R : Row) (D : Finset Point) (C : Type) :=
  RoutedSourceTransaction.SearchTape N D (Coins N (baseCap N)) (Coins N (childCap R N))
    (Tape C (N.size+1)) (tapeInverse N)

def restoreHead (m : Mode) (W : Word) : Word :=
  match W with
  | [] => []
  | first::rest =>
    match m with
    | .source p => {first with rational:=(p,1)::first.rational}::rest
    | .internal q _ => {first with algebraic:=(q,1)::first.algebraic}::rest

def restore {N : ℕ} (m : Mode) : Outcome N Word→Outcome N Word
  | .failed => .failed
  | .factor t proof => .factor t proof
  | .row W => .row (restoreHead m W)

@[simp] theorem restoreFlag {N : ℕ} (m : Mode) (out : Outcome N Word) :
    (restore m out).failedFlag=out.failedFlag := by cases out <;> rfl

def run (N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) (D : Finset Point)
    {n : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ) {C : Type}
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word) (bits : FrameTape N R D C) : Outcome N Word :=
  restore m (RoutedSourceTransaction.run (code N R m Q r D F fieldBad descend)
    (AuxiliaryStoppedQuota.inverse N) (tapeInverse N) bits ()).2

end AuxiliaryExecutedFrame
#print axioms AuxiliaryExecutedFrame.rationalSupport
#print axioms AuxiliaryExecutedFrame.algebraicSupport
#print axioms AuxiliaryExecutedFrame.restoreFlag
