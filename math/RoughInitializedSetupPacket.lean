module

public import RoughRationalPacketPrefix
public import RoughDyadicCoefficientCursor
public import LateStoppedFactorRate

@[expose] public section

/-! One initialized setup packet records the attained prime, offset,
coefficient list and field form. A reached factor stops before any
unneeded coefficient read. -/
noncomputable section
namespace RoughInitializedSetupPacket
open FairStoppedSuffix FairStoppedSuffix.Reader PhysicalRationalBits
open MainInternalChildLoop (Outcome)
open scoped Classical

structure Accepted (n : ℕ) where
  Q : ℕ
  r : ℕ
  coefficients : List (Option ℤ)
  field : FieldIncidences.Form (n+2)

def finish {N n : ℕ} [NeZero N] (base : ℕ→ℕ→FieldIncidences.Form (n+2))
    (head : Outcome N (ℕ×ℕ)) (coefficients : List (Option ℤ)) : Outcome N (Accepted n) :=
  match head with
  | .failed => .failed
  | .factor d h => .factor d h
  | .row (Q,r) => match PhysicalFieldSetup.run Q r (base Q r) coefficients with
    | .failed => .failed
    | .factor d h => .factor d h
    | .row field => .row ⟨Q,r,coefficients,field⟩

def forget {N n : ℕ} : Outcome N (Accepted n)→Outcome N (FieldIncidences.Form (n+2))
  | .failed => .failed
  | .factor d h => .factor d h
  | .row a => .row a.field

def reader {N n M b σ : ℕ} [NeZero N] (test : ℕ→Bool) (base : ℕ→ℕ→FieldIncidences.Form (n+2)) :
    Reader (Outcome N (Accepted n)) :=
  (RoughRationalPacketPrefix.reader N M (b^3) (b^2) test).bind fun head=>
    match head with
    | .failed => .done .failed
    | .factor d h => .done (.factor d h)
    | .row _ => (RoughDyadicCoefficientCursor.vectorReader σ b (n+2)).bind fun xs=>
        .done (finish base head xs)

def run {N n M b σ : ℕ} [NeZero N] (test : ℕ→Bool) (base : ℕ→ℕ→FieldIncidences.Form (n+2))
    (w : List Bool) : Option (Outcome N (Accepted n)×List Bool) :=
  (RoughRationalPacketPrefix.run N M (b^3) (b^2) test w).bind fun (head,tail)=>
    match head with
    | .failed => some (.failed,tail)
    | .factor d h => some (.factor d h,tail)
    | .row _ => (RoughDyadicCoefficientCursor.run σ b (n+2) tail).map fun (xs,last)=>
        (finish base head xs,last)

theorem read_eq {N n M b σ : ℕ} [NeZero N] (test : ℕ→Bool) (base : ℕ→ℕ→FieldIncidences.Form (n+2))
    (w : List Bool) : (reader (N:=N) (M:=M) (b:=b) (σ:=σ) test base).read w=
      run (N:=N) (M:=M) (b:=b) (σ:=σ) test base w := by
  rw [reader,execute_bind,RoughRationalPacketPrefix.read_eq,run]
  cases RoughRationalPacketPrefix.run N M (b^3) (b^2) test w with
  | none => rfl
  | some pair =>
    obtain ⟨head,tail⟩ := pair
    cases head with
    | failed => rfl
    | factor _ _ => rfl
    | row _ =>
      simp only [Option.bind_some,execute_bind,RoughDyadicCoefficientCursor.read_eq]
      cases RoughDyadicCoefficientCursor.run σ b (n+2) tail with
      | none => rfl
      | some pair => cases pair; rfl

theorem forget_eq {N n M b : ℕ} [NeZero N] (test : ℕ→Bool)
    (base : ℕ→ℕ→FieldIncidences.Form (n+2)) (t : PhysicalRationalGcd.Packet M b) :
    forget (finish base (RoughRationalPacketPrefix.evaluated (N:=N) test t.words) t.coeffs)=
      PhysicalRationalGcd.slot (N:=N) test base t := by
  rw [←RoughRationalPacketPrefix.slot_eq test base t]
  cases RoughRationalPacketPrefix.evaluated (N:=N) test t.words with
  | failed => rfl
  | factor _ _ => rfl
  | row pair =>
    obtain ⟨Q,r⟩ := pair
    change forget (finish (N:=N) base (.row (Q,r)) t.coeffs)=
      PhysicalFieldSetup.run (N:=N) Q r (base Q r) t.coeffs
    simp only [finish]
    cases PhysicalFieldSetup.run (N:=N) Q r (base Q r) t.coeffs <;> rfl

theorem mean_eq {N n M b σ : ℕ} [NeZero N] (test : ℕ→Bool)
    (base : ℕ→ℕ→FieldIncidences.Form (n+2)) (positive : 0<σ) (pay : Outcome N (Accepted n)→ℝ) :
    (reader (N:=N) (M:=M) (b:=b) (σ:=σ) test base).mean pay=
      OriginalRationalFieldExecution.uniform (fun t : DrawBits M (b^3) (b^2)=>
        DyadicCoefficientDraw.tape σ b (n+2)
          (fun xs=>pay (finish base (RoughRationalPacketPrefix.evaluated test t) xs))) := by
  rw [reader,mean_bind,RoughRationalPacketPrefix.mean_eq]
  apply congrArg OriginalRationalFieldExecution.uniform
  funext t
  rw [←RoughDyadicCoefficientCursor.mean_eq σ b (n+2) positive]
  cases RoughRationalPacketPrefix.evaluated (N:=N) test t with
  | failed => exact (mean_const _ _).symm
  | factor _ _ => exact (mean_const _ _).symm
  | row _ => exact mean_bind _ _ _

theorem slot_mean {N n M b σ : ℕ} [NeZero N] (test : ℕ→Bool)
    (base : ℕ→ℕ→FieldIncidences.Form (n+2)) (positive : 0<σ)
    (pay : Outcome N (FieldIncidences.Form (n+2))→ℝ) :
    (reader (N:=N) (M:=M) (b:=b) (σ:=σ) test base).mean (pay ∘ forget)=
      OriginalRationalFieldExecution.uniform (fun t : DrawBits M (b^3) (b^2)=>
        DyadicCoefficientDraw.tape σ b (n+2)
          (fun xs=>pay (PhysicalRationalGcd.slot (N:=N) test base ⟨t,xs⟩))) := by
  rw [mean_eq test base positive]
  apply congrArg OriginalRationalFieldExecution.uniform
  funext t
  apply congrArg (DyadicCoefficientDraw.tape σ b (n+2))
  funext xs
  exact congrArg pay (forget_eq test base ⟨t,xs⟩)

theorem main_mean {k N n : ℕ} [NeZero N] (large : 64≤N.size) (test : ℕ→Bool)
    (base : ℕ→ℕ→FieldIncidences.Form (n+2)) (pay : Outcome N (Accepted n)→ℝ) :
    (reader (N:=N) (M:=FifthIncomingNormalization.M N) (b:=N.size)
      (σ:=NativeLateMainSchedule.sigma k N) test base).mean pay=
      PhysicalRationalEarlyLaw.one (NativeLateMainRootTape.originalSampler k N large)
        (FifthIncomingNormalization.M N) (n+2) N.size (fun t=>
          pay (finish base (RoughRationalPacketPrefix.evaluated test t.words) t.coeffs)) :=
  mean_eq test base (NativeLateMainRootTape.sigmaPos k large) pay

theorem auxiliary_mean {k N n : ℕ} [NeZero N] (large : 64≤N.size) (test : ℕ→Bool)
    (base : ℕ→ℕ→FieldIncidences.Form (n+2)) (pay : Outcome N (Accepted n)→ℝ) :
    (reader (N:=N) (M:=LateAuxiliarySchedule.fieldHeight k N) (b:=N.size)
      (σ:=AuxiliaryPrintedScales.noise N) test base).mean pay=
      PhysicalRationalEarlyLaw.one (AuxiliaryActualRootLaw.sampler N large)
        (LateAuxiliarySchedule.fieldHeight k N) (n+2) N.size (fun t=>
          pay (finish base (RoughRationalPacketPrefix.evaluated test t.words) t.coeffs)) :=
  mean_eq test base (by unfold AuxiliaryPrintedScales.noise; exact Nat.pow_pos (by decide)) pay

end RoughInitializedSetupPacket

set_option linter.hashCommand false in
#print axioms RoughInitializedSetupPacket.read_eq
set_option linter.hashCommand false in
#print axioms RoughInitializedSetupPacket.mean_eq
set_option linter.hashCommand false in
#print axioms RoughInitializedSetupPacket.slot_mean
set_option linter.hashCommand false in
#print axioms RoughInitializedSetupPacket.main_mean
set_option linter.hashCommand false in
#print axioms RoughInitializedSetupPacket.auxiliary_mean
