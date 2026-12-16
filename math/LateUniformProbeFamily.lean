module

public import LateOpenedFamilyBudget
public import PhysicalPrintedProbeWidths
public import PhysicalProbePrecisionBound
public import NativeProbeLiteralTable
public import NativeProbeFailureArithmetic
import all NativeProbeLiteralTable

@[expose] public section

/-! Astra 6.2. One literal probe book on the physical late main/auxiliary
slots, with a single width that covers every possible later atom. -/
noncomputable section
namespace LateUniformProbeFamily
open Filter Finset Real NativeInitializedField NativeMixedLedger
open LateOpenedFieldColumns (Seed)
open NativeProbeRejectionTable (Bad assemble)
open PrivateVirtualUniform (prob)
open scoped Classical Topology
open private price_each from NativeProbeLiteralTable
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 150000

abbrev width (N : ℕ) : ℕ := 2^(2*N.size)

section Proposals
variable {N k : ℕ} {n : FieldSlot k→ℕ} (P : (i : FieldSlot k)→Proposal N (n i))

abbrev FieldTape (i : FieldSlot k) := NativeProbeLiteralField.Tape (P i) (width N)
abbrev Tape := ∀i,FieldTape P i
abbrev Tuple := ∀i,NativeProbeIdealField.Tuple (P i) (width N)

instance fieldFinite (i : FieldSlot k) : Fintype (FieldTape P i) :=
  inferInstanceAs (Fintype (NativeProbeLiteralField.Tape (P i) (width N)))

instance finite : Fintype (Tape P) := @Pi.instFintype (FieldSlot k) (FieldTape P) _ _ (fieldFinite P)

def run (t : Tape P) : Option (Tuple P) := assemble (fun i=>NativeProbeLiteralField.run (P i) (width N) (t i))

def Good (out : Tuple P) : Prop := ∀i,NativeProbeIdealField.Good (P i) (width N) (out i)

def family (out : Tuple P) := LateOpenedFieldColumns.family P (fun i v=>(out i v).val)

theorem drawn (out : Tuple P) (i : FieldSlot k) (v : Fin (LateOpenedFieldColumns.count (P i))) :
    ∃ s∈ProbePopulation.trials (ProbePrintedWindow.xNat (NativeProbeParameters.precision (P i) (width N))) (n i+2),
      ProbePopulation.proposal (ProbeRootEnumeration.roots (P i).f) s=some ((family P out).probes i v) :=
  NativeProbeIdealField.accepted (P i) (width N) (out i v)

theorem usable (out : Tuple P) (h : Good P out) (i : FieldSlot k) :
    SignedCertificates.Usable (((family P out).proposal i).beta) (((family P out).proposal i).f)
      (((family P out).proposal i).A) (NativePhysicalPrepared.keep ((family P out).bad i)) ((family P out).probes i) := h i

theorem guards [NeZero N] (out : Tuple P)
    (valid : ∀i,∃F,PhysicalFieldSetup.run (N:=N) (P i).Q (P i).r (P i).base (P i).tape=.row F) :
    NativeMixedPrepared.Family.Guards (family P out) := by
  have each (i : FieldSlot k) := NativeProbeCheckedFamily.guardOfReturn (P i) (valid i)
  exact ⟨fun i=>(each i).1,fun i=>(each i).2.1,fun i=>(each i).2.2⟩

theorem precisionFacts (i : FieldSlot k) :
    10≤NativeProbeParameters.precision (P i) (width N) ∧
      ProbeClassAllowance.bits (2*NativeProbeHeight.printedNormHeight (P i) (width N))≤
        NativeProbeParameters.precision (P i) (width N) := by
  let a:=P i
  let Z:=NativeProbeParameters.V a (width N)
  have h := ProbePrintedWindow.precision_ge N.size (n i+2) (NativeProbeParameters.H a) (NativeProbeParameters.Delta a)
    (NativeProbeParameters.D a) (NativeProbeParameters.G a) Z
  exact ⟨h.1,h.2.2.2.2.2.2.2⟩

def book (out : Tuple P) (old : ∀i : FieldSlot k,NativeMixedPrepared.Family.width (N:=N) i≤width N) :
    NativeMixedPrepared.Family.ProbeBook (family P out) where
  precision := fun i=>NativeProbeParameters.precision (P i) (width N)
  minimum := fun i=>(precisionFacts P i).1
  large := by
    intro i
    have mono : NativeProbeHeight.printedNormHeight (P i) (NativeMixedPrepared.Family.width (N:=N) i)≤
        NativeProbeHeight.printedNormHeight (P i) (width N) := by
      unfold NativeProbeHeight.printedNormHeight
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (old i) _) _)
    exact (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left _ mono)) _).trans (precisionFacts P i).2
  returned := drawn P out

theorem primeAbove (out : Tuple P) (i : FieldSlot k) (q : Fin (LateOpenedFieldColumns.count (P i))) :
    NativeProbeHeight.printedNormHeight (P i) (width N)<((family P out).probes i q).p := by
  have h:=precisionFacts P i
  exact (ProbePrintedWindow.smaller_than_window h.1 h.2).trans
    ((mem_Ioc.mp (NativePhysicalPrepared.probe_band (P i) (drawn P out i q))).1)

theorem normBelow (out : Tuple P) (i : FieldSlot k) (q : Fin (LateOpenedFieldColumns.count (P i)))
    (v : FieldIncidences.Point) (box : NativeReturnedBox.Box (width N) v) :
    FieldIncidences.norm (P i).form v<((family P out).probes i q).p :=
  (NativeProbeHeight.norm_le (P i) (width N) v box.1 box.2).trans_lt (primeAbove P out i q)

def rate (i : FieldSlot k) : ℝ :=
  1/(128*(N.size+1):ℝ)+(NativeProbeIdealField.count (P i):ℝ)*Real.exp (-(15/32)*(N.size:ℝ)^2) +
    (NativeProbeIdealField.count (P i):ℝ)*(NativeProbeIdealField.cap (P i) (width N):ℝ)*
      NativeProbeLiteralField.failure N (n i+2)

theorem fail_sum {c : ℝ} (hc : 0<c) {β : FieldSlot k→Option ProbeExceptionalMass.Zero}
    (a : ∀i,NativeProbeIdealField.Analytic (P i) (width N) c (β i)) :
    prob (fun t : Tape P=>Bad (Good P) (run P t))≤∑i,rate P i := by
  let A:=FieldTape P
  let S:=fun i=>NativeProbeIdealField.Tuple (P i) (width N)
  let draw:=fun i=>NativeProbeLiteralField.run (P i) (width N)
  let yes:=fun i=>NativeProbeIdealField.Good (P i) (width N)
  letI (i : FieldSlot k) : Fintype (A i) := fieldFinite P i
  haveI (i : FieldSlot k) : Nonempty (A i) := NativeProbeLiteralField.tape_live (P i) (width N)
  have sum := price_each (J:=FieldSlot k) (A:=A) (S:=S) draw yes (rate P)
    (fun i=>NativeProbeLiteralField.bad_price (P i) (width N) hc (a i))
  have eq : prob (fun t : Tape P=>Bad (Good P) (run P t))=
      @prob (∀i,A i) (@Pi.instFintype (FieldSlot k) A (fun i j=>Classical.propDecidable (i=j)) _ (fun _=>inferInstance))
        (fun t=>Bad (fun out : ∀i,S i=>∀j,yes j (out j)) (assemble (fun j=>draw j (t j)))) :=
    NativeProbeFiniteCoupling.sameProb _ _ _ _ (fun _=>Iff.rfl)
  rw [eq]
  exact sum

theorem finitePrice {c : ℝ} (hc : 0<c) {β : FieldSlot k→Option ProbeExceptionalMass.Zero}
    (a : ∀i,NativeProbeIdealField.Analytic (P i) (width N) c (β i))
    (large : 2048≤N.size) (slots : k≤N.size) (degrees : ∀i,2*(n i+2)≤N.size)
    (coeff : ∀i t,((P i).form t).natAbs≤N) :
    prob (fun t : Tape P=>Bad (Good P) (run P t))≤1/64 := by
  have big : 64≤N.size:=by omega
  have count (i : FieldSlot k) : NativeProbeIdealField.count (P i)≤N.size^8 :=
    PhysicalProbeSourceLaw.singleCap (P i) big (degrees i) (coeff i)
  have degree (i : FieldSlot k) : n i+2≤N.size := by have h:=degrees i; omega
  have precision (i : FieldSlot k) : NativeProbeParameters.precision (P i) (width N)≤N.size^10 :=
    (PhysicalProbePrecisionBound.precisionBound (P i) (width N) big (degrees i) (coeff i) le_rfl).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have size : Fintype.card (FieldSlot k)≤N.size+1:=by
    simp only [FieldSlot,Fintype.card_option,Fintype.card_fin]
    exact Nat.add_le_add_right slots _
  apply (fail_sum P hc a).trans
  have ls:=NativeProbeFailureArithmetic.total (fun i=>n i+2) (fun i=>NativeProbeParameters.precision (P i) (width N))
    (fun i=>NativeProbeIdealField.count (P i)) large size degree precision count
  simpa only [rate,NativeProbeLiteralField.failure,NativeProbeLiteralField.cycles,
    NativeProbeLiteralProposalLaw.debit,NativeProbeFailureArithmetic.x,Nat.cast_pow] using ls
end Proposals

end LateUniformProbeFamily
set_option linter.hashCommand false in
#print axioms LateUniformProbeFamily.book
set_option linter.hashCommand false in
#print axioms LateUniformProbeFamily.normBelow
set_option linter.hashCommand false in
#print axioms LateUniformProbeFamily.finitePrice
