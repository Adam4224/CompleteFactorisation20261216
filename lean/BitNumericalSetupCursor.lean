module

public import BitScreenArithmeticCutoffs
public import BitNumericalFieldSetup
public import BitPublicAttempt
public import Batteries.Tactic.OpenPrivate
import all BitSeedSelection

@[expose] public section

/-! The two setup scales are evaluated by integer and rational arithmetic.
The packet cursor consumes the same bits and keeps its first reply. -/
namespace BitNumericalSetupCursor

open BitSeedSelection.IntegerSchedule (mainTop mainHeight auxiliaryHeight ceilSqrt)
open NativeLateMainSchedule (baseBits sigma)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open MainInternalChildLoop (Outcome)
open LateOpenedFieldColumns (Seed)
open RoughFieldProbeComposition (Records)
open private mainLevel_eq from BitSeedSelection

set_option maxHeartbeats 1300000
set_option maxRecDepth 7500

def beta (k N : ℕ) : ℕ :=
  ⌈((BitSeedSelection.IntegerSchedule.auxiliaryDigit k:ℚ)/BitSeedSelection.IntegerSchedule.baseDenominator k)*BitSeedSelection.IntegerSchedule.mainTime N/(83/100)⌉₊

theorem beta_eq (k : ℕ) {N : ℕ} (pos : 0<N) : beta k N=baseBits k N := by
  apply Nat.pow_right_injective (by decide : 2≤2)
  exact ((BitScreenArithmeticCutoffs.base_eq k pos).trans (LatePrivateCutoffs.base_eq k N)).trans
    (NativeLateMainSchedule.terminal k N).symm

def mainScale (k N : ℕ) : ℕ :=
  (2^FifthWindowCase.boxBits (mainTop N) (beta k N))^2*N.size^10

theorem mainScale_eq (k : ℕ) {N : ℕ} (pos : 0<N) :
    mainScale k N=NativeLateMainSchedule.sigma k N := by
  unfold mainScale NativeLateMainSchedule.sigma NativeLateMainSchedule.width NativeLateMainSchedule.widthBits
  have top : mainTop N=FifthWindowCase.topBits N := mainLevel_eq pos 0
  rw [top,beta_eq k pos]

def auxScale (N : ℕ) : ℕ := 2^ceilSqrt N.size

theorem auxScale_eq (N : ℕ) : auxScale N=AuxiliaryPrintedScales.noise N := by
  simp only [auxScale,AuxiliaryPrintedScales.noise,BitSeedSelection.IntegerSchedule.ceilSqrt_eq]

def packet {N n height b scale : ℕ} [NeZero N] (test : ℕ→Bool)
    (base : ℕ→ℕ→FieldIncidences.Form (n+2)) (bits : List Bool) :
    Option (Outcome N (RoughInitializedSetupPacket.Accepted n)×List Bool) :=
  (BitNumericalRationalSetup.run N height (b^3) (b^2) test bits).bind fun (head,tail) =>
    match head with
    | .failed => some (.failed,tail)
    | .factor d h => some (.factor d h,tail)
    | .row _ => (RoughDyadicCoefficientCursor.run scale b (n+2) tail).map fun (xs,last) =>
      (BitNumericalFieldSetup.finish base head xs,last)

theorem packet_eq {N n height b scale : ℕ} [NeZero N] (test : ℕ→Bool)
    (base : ℕ→ℕ→FieldIncidences.Form (n+2)) (bits : List Bool) :
    packet (N:=N) (height:=height) (b:=b) (scale:=scale) test base bits=
      RoughInitializedSetupPacket.run (M:=height) (b:=b) (σ:=scale) test base bits := by
  simp only [packet,BitNumericalRationalSetup.run_eq,BitNumericalFieldSetup.finish_eq,RoughInitializedSetupPacket.run]
  rfl

variable {k N n m : ℕ} [NeZero N]

def main (test : ℕ→Bool) (S : Seed N n (M N)) (bits : List Bool) :
    Option (Outcome N (RoughInitializedSetupPacket.Accepted n)×List Bool) :=
  packet (height:=mainHeight N) (b:=N.size) (scale:=mainScale k N) test
    (fun Q r => FifthSourcePairCase.fixed n Q r (S.base.c Q r) (S.base.e Q r)) bits

def auxiliary (test : ℕ→Bool) (T : Seed N m (fieldHeight k N)) (bits : List Bool) :
    Option (Outcome N (RoughInitializedSetupPacket.Accepted m)×List Bool) :=
  packet (height:=auxiliaryHeight k N) (b:=N.size) (scale:=auxScale N) test
    (fun Q r => FifthSourcePairCase.fixed m Q r (T.base.c Q r) (T.base.e Q r)) bits

def run (test : ℕ→Bool) (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N)) (bits : List Bool) :
    Option (Outcome N (Records n m)×List Bool) :=
  (main (k:=k) test S bits).bind fun (h,rest) =>
    match h with
    | .failed => some (.failed,rest)
    | .factor d cert => some (.factor d cert,rest)
    | .row head => (RoughInitializedSetupPool.run (auxiliary test T) N.size rest).map fun (out,tail) =>
      (RoughSetupDataCursor.combine (.row head) out,tail)

theorem run_eq (test : ℕ→Bool) (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (pos : 0<N) (bits : List Bool) :
    run test S T bits=RoughSourcedProbeCursor.initial (k:=k) test S T bits := by
  unfold run main RoughSourcedProbeCursor.initial RoughSetupDataCursor.run
  rw [BitSeedSelection.IntegerSchedule.mainHeight_eq pos,mainScale_eq k pos,packet_eq]
  have other : auxiliary test T=RoughSourcedProbeCursor.auxiliary test T := by
    funext xs
    rw [auxiliary,BitSeedSelection.IntegerSchedule.auxiliaryHeight_eq pos,auxScale_eq,packet_eq]
    rfl
  simp only [other,RoughSourcedProbeCursor.auxiliary,RoughSetupDataCursor.combine]
  rfl

def route {α : Type} (failed : α) (found : {a : ℕ // 1<a ∧ a<N ∧ a∣N}→α)
    (x : Option (Outcome N (Records n m)×List Bool)) :
    (∀ p tail,x=some (.row p,tail)→RoughSourcedProbeCursor.Phase α) →
      RoughSourcedProbeCursor.Phase α := by
  cases x with
  | none => exact fun _=>none
  | some y =>
    obtain ⟨status,tail⟩ := y
    cases status with
    | failed => exact fun _=>some (failed,tail)
    | factor a cert => exact fun _=>some (found ⟨a,cert⟩,tail)
    | row p => exact fun next=>next p tail rfl

private theorem route_eq {α : Type} (failed : α) (found : {a : ℕ // 1<a ∧ a<N ∧ a∣N}→α)
    {x y : Option (Outcome N (Records n m)×List Bool)} (same : x=y)
    (next : ∀ p tail,y=some (.row p,tail)→RoughSourcedProbeCursor.Phase α) :
    route failed found x (fun p tail h=>next p tail (same.symm.trans h))=route failed found y next := by
  subst y
  rfl

def dispatch {α : Type} (test : ℕ→Bool) (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (pos : 0<N) (failed : α) (found : {a : ℕ // 1<a ∧ a<N ∧ a∣N}→α)
    (bits : List Bool)
    (onRow : ∀ p tail,RoughSourcedProbeCursor.initial (k:=k) test S T bits=some (.row p,tail) →
      RoughSourcedProbeCursor.Phase α) : RoughSourcedProbeCursor.Phase α :=
  route failed found (run test S T bits)
    (fun p tail reached=>onRow p tail ((run_eq test S T pos bits).symm.trans reached))

theorem dispatch_eq {α : Type} (test : ℕ→Bool) (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (pos : 0<N) (failed : α) (found : {a : ℕ // 1<a ∧ a<N ∧ a∣N}→α)
    (bits : List Bool) (onRow : ∀ p tail,RoughSourcedProbeCursor.initial (k:=k) test S T bits=some (.row p,tail) →
      RoughSourcedProbeCursor.Phase α) :
    dispatch test S T pos failed found bits onRow=
      RoughSourcedProbeCursor.dispatchReached test S T failed found bits onRow :=
  calc
    _ = route failed found (RoughSourcedProbeCursor.initial (k:=k) test S T bits) onRow :=
      route_eq failed found (run_eq test S T pos bits) onRow
    _ = _ := by
      unfold route RoughSourcedProbeCursor.dispatchReached
      generalize RoughSourcedProbeCursor.initial (k:=k) test S T bits = got at *
      cases got with
      | none => rfl
      | some out =>
        obtain ⟨answer,tail⟩ := out
        cases answer <;> rfl
end BitNumericalSetupCursor

set_option linter.hashCommand false in
#print axioms BitNumericalSetupCursor.dispatch_eq
