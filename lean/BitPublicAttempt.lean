module

public import Batteries.Tactic.OpenPrivate
public import BitSeedSelection
public import BitSeededFactor
public import NativeLiteralPrimeTest

@[expose] public section

/-! Astra 6.2. Public initialization for the rough-input cursor. The
dispatch uses only tests on public natural numbers. The two nonempty
field supports are certified from the packets actually returned. -/
namespace BitPublicAttempt

def numericGuard (N mainHeight auxiliaryHeight mainWidth auxiliaryWidth : ℕ) : Bool :=
  decide (N%2=1 ∧ 64≤N.size ∧ 4≤mainHeight ∧ 4≤auxiliaryHeight ∧
    mainWidth≤2^(2*N.size) ∧ auxiliaryWidth≤2^(2*N.size))

def guard (k N : ℕ) : Bool :=
  if N%2=1 ∧ 64≤N.size then
    numericGuard N (BitSeedSelection.IntegerSchedule.mainHeight N) (BitSeedSelection.IntegerSchedule.auxiliaryHeight k N)
      (BitSeedSelection.IntegerSchedule.mainWidth N) (BitSeedSelection.IntegerSchedule.auxiliaryWidth N)
  else false

noncomputable section
open FifthIncoming (envSize fieldPrimes offsets)
open FifthIncomingNormalization (M)
open FifthWindowCase (mainDegree)
open LateAuxiliarySchedule (fieldDegree fieldHeight)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open RoughSourcedProbeCursor (initial main auxiliary)
open PhysicalFieldSetup (stopFailure)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 8500

abbrev mainIndex (N : ℕ) := mainDegree N-2
abbrev auxiliaryIndex (k N : ℕ) := fieldDegree k N-2

theorem mainDegree_exact (N : ℕ) : mainIndex N+2=mainDegree N :=
  Nat.sub_add_cancel ((by decide : 2≤3).trans (ActualFieldDegree.rounding _).2.1)

theorem auxiliaryDegree_exact (k N : ℕ) : auxiliaryIndex k N+2=fieldDegree k N :=
  Nat.sub_add_cancel ((by decide : 2≤3).trans (ActualFieldDegree.rounding _).2.1)

abbrev Ready (k N : ℕ) :=
  N%2=1 ∧ 64≤N.size ∧ 4≤M N ∧ 4≤fieldHeight k N ∧
    NativeReturnedBox.mainWidth N≤LateUniformProbeFamily.width N ∧
    NativeAuxiliaryBox.sourceWidth N≤LateUniformProbeFamily.width N

theorem guard_iff {k N : ℕ} : guard k N=true ↔ Ready k N := by
  by_cases front : N%2=1 ∧ 64≤N.size
  · have pos : 0<N := Nat.size_pos.mp ((by decide : 0<64).trans_le front.2)
    rw [guard,if_pos front,
      BitSeedSelection.IntegerSchedule.mainHeight_eq pos,BitSeedSelection.IntegerSchedule.auxiliaryHeight_eq pos,
      BitSeedSelection.IntegerSchedule.mainWidth_eq pos,BitSeedSelection.IntegerSchedule.auxiliaryWidth_eq pos]
    exact decide_eq_true_iff
  · simp only [guard,if_neg front,Bool.false_eq_true,false_iff]
    exact fun h=>front ⟨h.1,h.2.1⟩

namespace Ready
variable {k N : ℕ} (ready : Ready k N)
include ready

theorem positiveBits : 0<N.size := (by decide : 0<64).trans_le ready.2.1

theorem neZero : NeZero N := ⟨(Nat.size_pos.mp ready.positiveBits).ne'⟩

theorem widths (i : NativeMixedLedger.FieldSlot N.size) :
    NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N := by
  cases i with
  | none => exact ready.2.2.2.2.1
  | some _ => exact ready.2.2.2.2.2

open BitSeedSelection (seed relabel)
open BitSeedSelection.IntegerSchedule in
def mainSeed : LateOpenedFieldColumns.Seed N (mainIndex N) (M N) :=
  let pos := Nat.size_pos.mp ready.positiveBits
  let h := mainHeight_eq pos
  let d := congrArg (fun x : ℕ=>x-2) (mainDegree_eq pos)
  relabel d h (seed N (BitSeedSelection.IntegerSchedule.mainDegree N-2) (mainHeight N)
    (Nat.odd_iff.mpr ready.1) (h.symm ▸ ready.2.2.1))

open BitSeedSelection.IntegerSchedule in
def auxiliarySeed : LateOpenedFieldColumns.Seed N (auxiliaryIndex k N) (fieldHeight k N) :=
  let pos := Nat.size_pos.mp ready.positiveBits
  let h := auxiliaryHeight_eq (k:=k) pos
  let d := congrArg (fun x : ℕ=>x-2) (auxiliaryDegree_eq (k:=k) pos)
  relabel d h (seed N (auxiliaryDegree k N-2) (auxiliaryHeight k N)
    (Nat.odd_iff.mpr ready.1) (h.symm ▸ ready.2.2.2.1))

theorem mainSeed_eq : ready.mainSeed=seed N (mainIndex N) (M N) (Nat.odd_iff.mpr ready.1) ready.2.2.1 := by
  unfold mainSeed
  dsimp only
  apply BitSeedSelection.relabel_seed

theorem auxiliarySeed_eq : ready.auxiliarySeed=seed N (auxiliaryIndex k N) (fieldHeight k N)
    (Nat.odd_iff.mpr ready.1) ready.2.2.2.1 := by
  unfold auxiliarySeed
  dsimp only
  apply BitSeedSelection.relabel_seed

end Ready

private theorem firstHit {k n q : ℕ} (candidate : RoughRationalPacketPrefix.Bits k→Option ℕ)
    {bits tail : List Bool}
    (seen : RoughRationalPacketPrefix.readFirst candidate n bits=some (some q,tail)) :
    ∃ word,candidate word=some q := by
  induction n generalizing bits with
  | zero => simp [RoughRationalPacketPrefix.readFirst] at seen
  | succ n ih =>
    unfold RoughRationalPacketPrefix.readFirst at seen
    cases read : RoughRationalPacketPrefix.readBits k bits with
    | none => simp [read] at seen
    | some out =>
      obtain ⟨word,rest⟩ := out
      cases hit : candidate word with
      | none => exact ih (by simpa only [read,Option.bind_some,hit] using seen)
      | some a =>
        have same : some (some a,rest)=some (some q,tail) := by
          simpa only [read,Option.bind_some,hit] using seen
        exact ⟨word,hit.trans (congrArg Prod.fst (Option.some.inj same))⟩

private theorem prefixSupport {N h p o Q r : ℕ} [NeZero N] (test : ℕ→Bool)
    (correct : ∀q,test q=true ↔ q.Prime) {bits tail : List Bool}
    (seen : RoughRationalPacketPrefix.run N h p o test bits=some (.row (Q,r),tail)) :
    0<envSize h := by
  unfold RoughRationalPacketPrefix.run at seen
  cases prime : RoughRationalPacketPrefix.readFirst (PhysicalRationalBits.primeWord test h) p bits with
  | none => simp [prime] at seen
  | some pair =>
    obtain ⟨out,rest⟩ := pair
    cases out with
    | none => simp [prime] at seen
    | some q =>
      cases unit : GuardedPublicDependency.guardUnit (q:ZMod N) with
      | error e => cases e <;> simp [prime,unit,stopFailure] at seen
      | ok _ =>
        cases off : RoughRationalPacketPrefix.readFirst (PhysicalRationalBits.offsetWord h) o rest with
        | none => simp [prime,unit,off] at seen
        | some place =>
          obtain ⟨loc,left⟩ := place
          cases loc with
          | none => simp [prime,unit,off] at seen
          | some x =>
            obtain ⟨qw,qwHit⟩ := firstHit _ prime
            obtain ⟨xw,xwHit⟩ := firstHit _ off
            rw [PhysicalRationalBits.primeWord_eq test correct h qw] at qwHit
            have qm : q∈fieldPrimes h := ((OriginalRationalFieldDraw.primeSupport h _ _).mp qwHit).1
            have xm : x∈offsets h := PhysicalRationalAffine.affine_sound (h/2) (3*h/4) _ xwHit
            exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨q,qm⟩))
              (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,xm⟩))

private theorem slotSupport {N n h b σ : ℕ} [NeZero N] (test : ℕ→Bool)
    (correct : ∀q,test q=true ↔ q.Prime) (base : ℕ→ℕ→FieldIncidences.Form (n+2))
    {bits tail : List Bool} {a : Accepted n}
    (seen : RoughInitializedSetupPacket.run (N:=N) (M:=h) (b:=b) (σ:=σ) test base bits=
      some (.row a,tail)) : 0<envSize h := by
  unfold RoughInitializedSetupPacket.run at seen
  cases packet : RoughRationalPacketPrefix.run N h (b^3) (b^2) test bits with
  | none => simp [packet] at seen
  | some out =>
    obtain ⟨result,rest⟩ := out
    cases result with
    | failed => simp [packet] at seen
    | factor _ _ => simp [packet] at seen
    | row pair =>
      obtain ⟨Q,r⟩ := pair
      exact prefixSupport test correct packet

theorem supports {k N : ℕ} (ready : Ready k N) [NeZero N] (test : ℕ→Bool)
    (correct : ∀q,test q=true ↔ q.Prime) {bits tail : List Bool}
    {p : RoughFieldProbeComposition.Records (mainIndex N) (auxiliaryIndex k N)}
    (seen : initial (k:=k) test ready.mainSeed ready.auxiliarySeed bits=some (.row p,tail)) :
    0<envSize (M N) ∧ 0<envSize (fieldHeight k N) := by
  obtain ⟨rest,first,last⟩ := RoughSourcedProbeCursor.trace test ready.mainSeed ready.auxiliarySeed seen
  obtain ⟨size,all⟩ := RoughSetupDataCursor.all_reached (auxiliary test ready.auxiliarySeed) N.size last
  have firstIndex : 0<p.2.length := size.symm ▸ ready.positiveBits
  obtain ⟨_,_,returned⟩ := all (p.2.get ⟨0,firstIndex⟩) (List.get_mem _ ⟨0,firstIndex⟩)
  exact ⟨slotSupport test correct ready.mainSeed.base.form first,
    slotSupport test correct ready.auxiliarySeed.base.form returned⟩

def runReady {k N : ℕ} (ready : Ready k N) (rh : RiemannHypothesis)
    (grh : CharacterAbel.GRH) (C d : ℕ) (bits : List Bool) : BitSeededFactor.Phase N :=
  letI := ready.neZero
  let test := NativeLiteralPrimeTest.test
  let correct := NativeLiteralPrimeTest.correct rh grh
  RoughSourcedProbeCursor.dispatchReached test ready.mainSeed ready.auxiliarySeed none some bits
    (fun p tail seen=>
      let has := supports ready test correct seen
      let cert := RoughSourcedProbeCursor.certify test correct ready.mainSeed ready.auxiliarySeed
        ready.2.1 ready.positiveBits has.1 has.2 seen
      RoughSourcedProbeCursor.probeStage test correct ready.mainSeed ready.auxiliarySeed
        ready.2.1 ready.positiveBits has.1 has.2 ready.widths none p cert
        (fun D table rest=>some (ReachedEveryProbeTable.run D table rh grh C d rest)) tail)

def run (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ)
    (bits : List Bool) : BitSeededFactor.Phase N :=
  if h : guard k N=true then runReady (guard_iff.mp h) rh grh C d bits else some (none,bits)

theorem run_eq_seeded {k N : ℕ} (ready : Ready k N) (env : 0<envSize (M N))
    (pool : 0<envSize (fieldHeight k N)) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C d : ℕ) (bits : List Bool) :
    run k N rh grh C d bits =
      (letI := ready.neZero
       BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
         ready.mainSeed ready.auxiliarySeed ready.2.1 ready.positiveBits env pool ready.widths rh grh C d bits) := by
  have h : guard k N=true := guard_iff.mpr ready
  rw [run,dif_pos h]; rfl

theorem sound {k N C d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {bits tail : List Bool} {x : BitSeededFactor.Hit N}
    (_seen : run k N rh grh C d bits=some (some x,tail)) :
    1<x.val ∧ x.val<N ∧ x.val∣N := x.property

end
end BitPublicAttempt
set_option linter.hashCommand false in
#print axioms BitPublicAttempt.run_eq_seeded
set_option linter.hashCommand false in
#print axioms BitPublicAttempt.sound
