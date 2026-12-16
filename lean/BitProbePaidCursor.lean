module

public import Batteries.Tactic.OpenPrivate
public import BitProbeDensePaid
public import BitProbeDenseCursor
public import BitProbePaidLoops
import all BitProbeDenseCursor

@[expose] public section

/-! The charged probe cursor uses only resident coefficients, integer
metadata and the bits it actually consumes. The family bound sums one
budget for each field. The success comparison preserves the exact tail. -/
namespace BitProbePaidCursor

open NativeInitializedField (Proposal)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open BitIntegerProbeCursor (Exact)
open NativeLiteralPrimeTest (test)
open NativeProbeLiteralField (cycles Raw)
open BitProbePaidLoops (Run first first_bound first_value seq seq_value seq_bound)
open BitProbeDensePaid (paid paid_value paid_bound cap width)
open private tag_congr from BitProbeDenseCursor
open BitProbeDenseCursor (draw draw_sound)

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 25000

section Field
variable {N n : ℕ} (P : Proposal N n) (w : ℕ) (correct : ∀p,test p=true↔p.Prime)
  (A : ℕ) (F : FieldIncidences.Form (n+2)) (same : F=P.form)

def attempt (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : Raw P w) :
    Option (SignedCertificates.Probe P.f) × ℕ := by
  let x := 2^(T^8)
  let tape : NativeProbeLiteralProposal.Tape x (n+2) (cycles N) := by
    rw [show x=NativeProbeIdealField.window P w by simp only [x,h,NativeProbeIdealField.window,
      NativeProbeIdealField.prec,ProbePrintedWindow.xNat]]
    exact t
  let guard : NativeProbeLiteralProposal.Guard (NativeSampledPolynomial.ofForm F) x (n+2) := by
    simpa only [same,x,h,NativeProbeIdealField.window,NativeProbeIdealField.prec,ProbePrintedWindow.xNat]
      using NativeProbeLiteralField.physical_guard P w
  rw [show P.f=NativeSampledPolynomial.ofForm F by
    change NativeSampledPolynomial.ofForm P.form=NativeSampledPolynomial.ofForm F
    rw [same]]
  exact paid F x (n+2) (cycles N) correct A guard tape

theorem attempt_value (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : Raw P w) :
    (attempt P w correct A F same T h t).1=draw P w test correct F same T h t := by
  subst F
  subst T
  exact paid_value P.form (NativeProbeIdealField.window P w) (n+2) (cycles N) correct A
    (NativeProbeLiteralField.physical_guard P w) t

def report (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : Raw P w) :
    Option (NativeProbeIdealField.Population P w) × ℕ :=
  let q := attempt P w correct A F same T h t
  (@NativeProbeCappedDraw.tag (SignedCertificates.Probe P.f) (fun z => z∈NativeProbeInitializedTuple.pop P w)
    q.1 (fun z hit => draw_sound P w test correct F same T h t z
      ((attempt_value P w correct A F same T h t).symm.trans hit)),q.2)

theorem report_value (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : Raw P w) :
    (report P w correct A F same T h t).1 = BitProbeDenseCursor.reported P w test correct F same T h t :=
  tag_congr (attempt_value P w correct A F same T h t) _ _

def proposalCap (A N : ℕ) {d : ℕ} (F : FieldIncidences.Form d) (T : ℕ) :=
  cap A d (width F) (2^(T^8)) d (cycles N)

theorem report_bound (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : Raw P w) :
    (report P w correct A F same T h t).2 ≤ proposalCap A N F T := by
  subst F
  subst T
  exact paid_bound P.form (NativeProbeIdealField.window P w) (n+2) (cycles N) correct A
    (NativeProbeLiteralField.physical_guard P w) t

/-- Reading a full packed block, reversing and indexing its bits, and
computing the word addresses. A depleted block is charged in full. -/
def packet (A N d T : ℕ) :=
  let bits := NativeProbePackedBits.bitCap (T^8) d (cycles N)
  128*(bits+1)*(A+bits.size+d+T^8+2)^2

def field (a : ProbeNumbers) (ok : Exact P w a) (input : List Bool) :
    Run (NativeProbeIdealField.Tuple P w) :=
  let trial := first (BitProbePackedReader.raw P w a.precision ok.precision)
    (packet A N (n+2) a.precision) (report P w correct A F same a.precision ok.precision) a.cap
  let q := seq a.count (fun _ => trial) input
  (q.1.map (fun (out,tail) =>
    (out.map (fun x i => x ⟨i.val, by rw [ok.count]; exact i.isLt⟩),tail)),q.2)

def fieldCap (A N : ℕ) {d : ℕ} (F : FieldIncidences.Form d) (a : ProbeNumbers) :=
  a.count*(a.cap*(packet A N d a.precision+proposalCap A N F a.precision+1)+1+1)+1

theorem field_value (a : ProbeNumbers) (ok : Exact P w a) (input : List Bool) :
    (field P w correct A F same a ok input).1 = RoughProbeFamilyReader.fieldCursor P w test correct input := by
  rw [← BitProbeDenseCursor.field_value P w test correct F same a ok input]
  simp only [field,seq_value,first_value,report_value,BitProbeDenseCursor.field,BitProbePackedReader.trial]

theorem field_bound (a : ProbeNumbers) (ok : Exact P w a) (input : List Bool) :
    (field P w correct A F same a ok input).2 ≤ fieldCap A N F a := by
  unfold field fieldCap
  dsimp only
  apply seq_bound
  intro i xs
  exact first_bound _ _ _ _ _ _ (report_bound P w correct A F same _ _)

end Field

section Family
variable {N k : ℕ} {n : FieldSlot k → ℕ} (P : (i : FieldSlot k) → Proposal N (n i))
    (F : (i : FieldSlot k) → FieldIncidences.Form (n i+2)) (same : ∀i,F i=(P i).form)
    (a : FieldSlot k → ProbeNumbers)
    (cert : ∀ i,a i=RoughReachedSetupData.numbers (P i) (LateUniformProbeFamily.width N))
    (correct : ∀p,test p=true↔p.Prime) (A : ℕ)

def family (bits : List Bool) :=
  BitProbePaidLoops.family k (fun i =>
    field (P i) (LateUniformProbeFamily.width N) correct A (F i) (same i) (a i)
      (by rw [cert i]
          obtain ⟨_,_,_,prec,count,bound⟩ := RoughReachedSetupData.numbers_exact (P i) (LateUniformProbeFamily.width N)
          exact ⟨prec,count,bound⟩)) bits

theorem family_value (bits : List Bool) :
    (family P F same a cert correct A bits).1 = RoughProbeFamilyReader.runCursor P test correct bits := by
  simp only [family,BitProbePaidLoops.family_value,field_value,RoughProbeFamilyReader.runCursor]

theorem family_bound (bits : List Bool) :
    (family P F same a cert correct A bits).2 ≤
      (∑ i : FieldSlot k, fieldCap A N (F i) (a i))+k+2 := by
  unfold family
  exact BitProbePaidLoops.family_sum _ _ _ (fun i => fieldCap A N (F i) (a i))
    (fun i xs => field_bound _ _ _ _ _ _ _ _ xs)

end Family
end BitProbePaidCursor

set_option linter.hashCommand false in
#print axioms BitProbePaidCursor.family_value
set_option linter.hashCommand false in
#print axioms BitProbePaidCursor.family_bound
