module

public import RoughRationalPacketPrefix
public import NativeProbePackedBits
public import NativeProbeOperational
import all OriginalRationalFieldExecution

@[expose] public section

/-! A reached proposal reads its explicit packed trial word from the
unread fair suffix. Conditional first success has the original capped
product law. No separating predicate is part of either reader. -/
noncomputable section
namespace RoughProbeTrialReader
open FairStoppedSuffix FairStoppedSuffix.Reader NativeInitializedField
open scoped Classical
open private uniformPair from OriginalRationalFieldExecution
open NativeProbeLiteralField (tag_scan)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

local notation "avg" => OriginalRationalFieldExecution.uniform

variable {N n : ℕ} (P : Proposal N n) (w : ℕ)
local notation "e" => NativeProbeArrayBits.e P w
local notation "b" => NativeProbeLiteralField.cycles N
abbrev wordWidth := NativeProbePackedBits.bitCap e (n+2) b

def unpack : NativeProbeFairBits.Bits (wordWidth P w) ≃ NativeProbeLiteralField.Raw P w :=
  (NativeProbePackedBits.packed e (n+2) b (by omega)).symm.trans (NativeProbeArrayBits.raw P w)

def rawReader : Reader (NativeProbeLiteralField.Raw P w) :=
  (RoughRationalPacketPrefix.bitReader (wordWidth P w)).bind (fun bits=>.done (unpack P w bits))

def rawCursor (bits : List Bool) : Option (NativeProbeLiteralField.Raw P w×List Bool) :=
  (RoughRationalPacketPrefix.readBits (wordWidth P w) bits).map (fun (r,tail)=>(unpack P w r,tail))

theorem raw_read (bits : List Bool) : (rawReader P w).read bits=rawCursor P w bits := by
  rw [rawReader,execute_bind,RoughRationalPacketPrefix.bit_read,rawCursor]
  cases RoughRationalPacketPrefix.readBits (wordWidth P w) bits with
  | none => rfl
  | some pair => cases pair; rfl

theorem raw_mean (f : NativeProbeLiteralField.Raw P w→ℝ) : (rawReader P w).mean f=avg f := by
  rw [rawReader,mean_bind]
  change (RoughRationalPacketPrefix.bitReader (wordWidth P w)).mean (fun bits=>f (unpack P w bits))=avg f
  rw [RoughRationalPacketPrefix.bit_mean]
  exact PhysicalRationalBits.uniformEquiv (unpack P w) f

def trialReader (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) :
    Reader (Option (SignedCertificates.Probe P.f)) :=
  (rawReader P w).bind (fun t=>.done (NativeProbeOperational.trial test correct P w t))

def trialCursor (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) (bits : List Bool) :
    Option (Option (SignedCertificates.Probe P.f)×List Bool) :=
  (RoughRationalPacketPrefix.readBits (wordWidth P w) bits).map fun (r,tail)=>
    (NativeProbeOperational.trial test correct P w (unpack P w r),tail)

theorem trial_read (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) (bits : List Bool) :
    (trialReader P w test correct).read bits=trialCursor P w test correct bits := by
  rw [trialReader,rawReader,execute_bind,execute_bind,RoughRationalPacketPrefix.bit_read,trialCursor]
  cases RoughRationalPacketPrefix.readBits (wordWidth P w) bits with
  | none => rfl
  | some pair => cases pair; rfl

theorem trial_mean (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (f : Option (SignedCertificates.Probe P.f)→ℝ) :
    (trialReader P w test correct).mean f=avg (fun t=>f (NativeProbeLiteralField.trial P w t)) := by
  rw [trialReader,mean_bind,raw_mean]
  simp only [Reader.mean,NativeProbeOperational.trial_eq]

def firstReader {A B : Type*} (word : Reader A) (test : A→Option B) : ℕ→Reader (Option B)
  | 0 => .done none
  | n+1 => word.bind fun a=>match test a with
    | none => firstReader word test n
    | some y => .done (some y)

def firstCursor {A B : Type*} (word : List Bool→Option (A×List Bool)) (test : A→Option B) :
    ℕ→List Bool→Option (Option B×List Bool)
  | 0,bits => some (none,bits)
  | n+1,bits => (word bits).bind fun (a,tail)=>match test a with
    | none => firstCursor word test n tail
    | some y => some (some y,tail)

theorem first_read {A B : Type*} (word : Reader A) (cursor : List Bool→Option (A×List Bool))
    (agrees : ∀bits,word.read bits=cursor bits) (test : A→Option B) (n : ℕ) (bits : List Bool) :
    (firstReader word test n).read bits=firstCursor cursor test n bits := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    rw [firstReader,execute_bind,agrees,firstCursor]
    cases cursor bits with
    | none => rfl
    | some pair =>
      obtain ⟨a,tail⟩ := pair
      cases h : test a <;> simp only [h,Option.bind_some,Reader.read,ih]

theorem first_mean {A B : Type*} [Fintype A] [Nonempty A] (word : Reader A) (test : A→Option B)
    (uniform : ∀ f : A→ℝ,word.mean f=avg f) (n : ℕ) (pay : Option B→ℝ) :
    (firstReader word test n).mean pay=
      avg (fun t : Fin n→A=>pay (NativeProbeFirstSuccess.run test n t)) := by
  induction n with
  | zero =>
    exact (PrivateVirtualUniform.avg_const (A:=Fin 0→A) (pay none)).symm
  | succ n ih =>
    let pack := (NativeProbeFirstSuccess.splitTape (A:=A) n).symm
    have book := PhysicalRationalBits.uniformEquiv pack
      (fun t=>pay (NativeProbeFirstSuccess.run test (n+1) t))
    rw [firstReader,mean_bind,uniform,←book]
    rw [uniformPair (fun (a : A) (tail : Fin n→A)=>
      pay (NativeProbeFirstSuccess.run test (n+1) (pack (a,tail))))]
    apply congrArg avg
    funext a
    have chosen (tail : Fin n→A) : NativeProbeFirstSuccess.run test (n+1) (pack (a,tail))=
        match test a with | none=>NativeProbeFirstSuccess.run test n tail | some y=>some y := by
      change NativeProbeFirstSuccess.run test (n+1) (Fin.cases a tail)=_
      rw [NativeProbeFirstSuccess.run,Fin.cases_zero]
      simp only [Fin.cases_succ]; rfl
    simp_rw [chosen]
    cases test a with
    | none => exact ih
    | some out => exact (PrivateVirtualUniform.avg_const (A:=Fin n→A) (pay (some out))).symm

attribute [local irreducible] NativeProbeLiteralField.trial NativeProbeInitializedTuple.pop
  NativeProbeParameters.precision ProbePrintedWindow.xNat

def reported (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (t : NativeProbeLiteralField.Raw P w) : Option (NativeProbeIdealField.Population P w) :=
  NativeProbeCappedDraw.tag (fun q=>q∈NativeProbeInitializedTuple.pop P w)
    (NativeProbeOperational.trial test correct P w t)
    (fun q ok=>NativeProbeOperational.trial_sound test correct P w t q ok)

private theorem reported_forget (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (t : NativeProbeLiteralField.Raw P w) :
    (reported P w test correct t).map Subtype.val=NativeProbeOperational.trial test correct P w t := by
  have generic {A : Type} (ok : A→Prop) (x : Option A) (safe : ∀y,x=some y → ok y) :
      (NativeProbeCappedDraw.tag ok x safe).map Subtype.val=x := by cases x <;> rfl
  exact generic _ _ _

private theorem first_forget (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (m : ℕ) (t : Fin m→NativeProbeLiteralField.Raw P w) :
    (NativeProbeFirstSuccess.run (reported P w test correct) m t).map Subtype.val=
      NativeProbeFirstSuccess.run (NativeProbeOperational.trial test correct P w) m t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [NativeProbeFirstSuccess.run,NativeProbeFirstSuccess.run,←reported_forget P w test correct]
    cases reported P w test correct (t 0) with
    | none => exact ih (fun i=>t i.succ)
    | some _ => rfl

theorem block_eq (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (t : Fin (NativeProbeIdealField.cap P w)→NativeProbeLiteralField.Raw P w) :
    NativeProbeFirstSuccess.run (reported P w test correct) (NativeProbeIdealField.cap P w) t=
      NativeProbeLiteralField.executeBlock P w t := by
  rw [←NativeProbeOperational.block_eq test correct]
  unfold NativeProbeOperational.block tag_scan
  have forget := first_forget P w test correct _ t
  cases h : NativeProbeFirstSuccess.run (reported P w test correct) (NativeProbeIdealField.cap P w) t with
  | none =>
    symm
    apply (NativeProbeCappedDraw.tag_none _ _ _).mpr
    simpa only [h,Option.map] using forget.symm
  | some out =>
    symm
    apply (NativeProbeCappedDraw.tag_some _ _ _ out).mpr
    simpa only [h,Option.map] using forget.symm

def blockReader (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) :=
  firstReader (rawReader P w) (reported P w test correct) (NativeProbeIdealField.cap P w)

def blockCursor (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) :=
  firstCursor (rawCursor P w) (reported P w test correct) (NativeProbeIdealField.cap P w)

theorem block_read (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) (bits : List Bool) :
    (blockReader P w test correct).read bits=blockCursor P w test correct bits :=
  first_read _ _ (raw_read P w) _ _ bits

theorem block_mean (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (pay : Option (NativeProbeIdealField.Population P w)→ℝ) :
    (blockReader P w test correct).mean pay=
      avg (fun t=>pay (NativeProbeLiteralField.executeBlock P w t)) := by
  letI : Nonempty (NativeProbeLiteralField.Raw P w) :=
    ⟨unpack P w (fun _=>false)⟩
  rw [blockReader,first_mean _ _ (raw_mean P w)]
  simp_rw [block_eq P w test correct]

end RoughProbeTrialReader

set_option linter.hashCommand false in
#print axioms RoughProbeTrialReader.trial_mean
set_option linter.hashCommand false in
#print axioms RoughProbeTrialReader.trial_read
set_option linter.hashCommand false in
#print axioms RoughProbeTrialReader.first_mean
set_option linter.hashCommand false in
#print axioms RoughProbeTrialReader.block_mean
set_option linter.hashCommand false in
#print axioms RoughProbeTrialReader.block_read
