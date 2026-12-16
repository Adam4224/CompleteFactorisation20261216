module

public import BitProbeDenseProposal
public import BitProbePackedReader

@[expose] public section

/-! Astra 6.2. Use the cached integer probe metadata and the dense
finite-field trial on the exact reached packet and unused suffix. -/
namespace BitProbeDenseCursor

open NativeInitializedField (Proposal)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open BitIntegerProbeCursor (Exact)

set_option maxHeartbeats 7700000
set_option maxRecDepth 26000

section Field
variable {N n : ℕ} (P : Proposal N n) (w : ℕ)
  (test : ℕ→Bool) (correct : ∀p,test p=true↔p.Prime)

def draw (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : NativeProbeLiteralField.Raw P w) :
    Option (SignedCertificates.Probe P.f) := by
  let x := 2^(T^8)
  let b := NativeProbeLiteralField.cycles N
  let tape : NativeProbeLiteralProposal.Tape x (n+2) b := by
    rw [show x=NativeProbeIdealField.window P w by simp only [x,h,NativeProbeIdealField.window,
      NativeProbeIdealField.prec,ProbePrintedWindow.xNat]]
    exact t
  have guard : NativeProbeLiteralProposal.Guard (NativeSampledPolynomial.ofForm F) x (n+2) := by
    simpa only [same,x,h,NativeProbeIdealField.window,NativeProbeIdealField.prec,ProbePrintedWindow.xNat]
      using NativeProbeLiteralField.physical_guard P w
  let out := BitProbeDenseProposal.withPrime F x (n+2) b test correct guard tape
  rw [show P.f=NativeSampledPolynomial.ofForm F by
    change NativeSampledPolynomial.ofForm P.form=NativeSampledPolynomial.ofForm F
    rw [same]]
  exact out

private theorem draw_value (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : NativeProbeLiteralField.Raw P w) :
    draw P w test correct F same T h t=NativeProbeOperationalRoots.withPrime P.f
      (NativeProbeIdealField.window P w) (n+2) (NativeProbeLiteralField.cycles N) test correct
      (NativeProbeLiteralField.physical_guard P w) t := by
  subst F
  subst T
  exact BitProbeDenseProposal.withPrime_value P.form (NativeProbeIdealField.window P w) (n+2)
    (NativeProbeLiteralField.cycles N) test correct (NativeProbeLiteralField.physical_guard P w) t

theorem draw_sound (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : NativeProbeLiteralField.Raw P w)
    (q : SignedCertificates.Probe P.f) (seen : draw P w test correct F same T h t=some q) :
    q∈NativeProbeInitializedTuple.pop P w :=
  NativeProbeOperational.trial_sound test correct P w t q
    ((draw_value P w test correct F same T h t).symm.trans seen)

def reported (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : NativeProbeLiteralField.Raw P w) :
    Option (NativeProbeIdealField.Population P w) :=
  @NativeProbeCappedDraw.tag (SignedCertificates.Probe P.f) (fun q=>q∈NativeProbeInitializedTuple.pop P w)
    (draw P w test correct F same T h t)
    (draw_sound P w test correct F same T h t)

private theorem tag_congr {α : Type} {ok : α→Prop} {a b : Option α} (eq : a=b)
    (ha : ∀q, a=some q → ok q) (hb : ∀q, b=some q → ok q) :
    NativeProbeCappedDraw.tag ok a ha=NativeProbeCappedDraw.tag ok b hb := by
  subst b
  rfl

theorem reported_value (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : NativeProbeLiteralField.Raw P w) :
    reported P w test correct F same T h t=BitIntegerProbeCursor.reported P w test correct F same T h t := by
  subst F
  subst T
  unfold reported BitIntegerProbeCursor.reported
  exact tag_congr (draw_value P w test correct P.form rfl _ rfl t) _ _

def field (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (a : ProbeNumbers) (ok : Exact P w a) (input : List Bool) :
    Option (Option (NativeProbeIdealField.Tuple P w)×List Bool) :=
  let trial := BitProbePackedReader.trial P w a.precision ok.precision
    (reported P w test correct F same a.precision ok.precision) a.cap
  (RoughProbeFamilyReader.seqCursor a.count (fun _=>trial) input).map fun (out,tail)=>
    (out.map (fun x i=>x ⟨i.val, by rw [ok.count]; exact i.isLt⟩),tail)

theorem field_value (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (a : ProbeNumbers) (ok : Exact P w a) (input : List Bool) :
    field P w test correct F same a ok input=RoughProbeFamilyReader.fieldCursor P w test correct input := by
  have eq : reported P w test correct F same a.precision ok.precision=
      BitIntegerProbeCursor.reported P w test correct F same a.precision ok.precision :=
    funext (reported_value P w test correct F same a.precision ok.precision)
  rw [field,eq,BitProbePackedReader.trial,BitProbePackedReader.raw_eq]
  exact BitIntegerProbeCursor.field_value P w test correct F same a ok input

end Field

def family {N k : ℕ} {n : FieldSlot k → ℕ} (P : (i : FieldSlot k) → Proposal N (n i))
    (F : (i : FieldSlot k) → FieldIncidences.Form (n i+2)) (same : ∀i,F i=(P i).form)
    (a : FieldSlot k → ProbeNumbers)
    (cert : ∀ i,a i=RoughReachedSetupData.numbers (P i) (LateUniformProbeFamily.width N))
    (test : ℕ→Bool) (correct : ∀p,test p=true↔p.Prime) :=
  RoughProbeFamilyReader.optionCursor k (fun i=>
    field (P i) (LateUniformProbeFamily.width N) test correct (F i) (same i) (a i)
      (by rw [cert i];
          obtain ⟨_,_,_,prec,count,cap⟩ := RoughReachedSetupData.numbers_exact (P i) (LateUniformProbeFamily.width N)
          exact ⟨prec,count,cap⟩))

theorem family_value {N k : ℕ} {n : FieldSlot k → ℕ} (P : (i : FieldSlot k) → Proposal N (n i))
    (F : (i : FieldSlot k) → FieldIncidences.Form (n i+2)) (same : ∀i,F i=(P i).form)
    (a : FieldSlot k → ProbeNumbers)
    (cert : ∀ i,a i=RoughReachedSetupData.numbers (P i) (LateUniformProbeFamily.width N))
    (test : ℕ→Bool) (correct : ∀p,test p=true↔p.Prime) :
    family P F same a cert test correct=RoughProbeFamilyReader.runCursor P test correct := by
  unfold family RoughProbeFamilyReader.runCursor
  apply congrArg (RoughProbeFamilyReader.optionCursor k)
  funext i input
  exact field_value (P i) _ test correct (F i) (same i) (a i) _ input

end BitProbeDenseCursor

set_option linter.hashCommand false in
#print axioms BitProbeDenseCursor.family_value
