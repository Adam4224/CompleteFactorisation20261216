module

public import BitDenseSeededPaidTerminal
public import BitDenseSeededWatchdog
public import BitJoinedAttempt
public import BitSeededSuccess
public import BitOrderedBaseSeed
public import BitNumericalSetupCursor
public import Batteries.Tactic.OpenPrivate
import all BitPublicAttempt
import all BitSeedSelection

@[expose] public section

/-! Direct numerical preliminary, guarded seed selection, and the paid
public continuation on the same suffix. -/
namespace BitDirectJoinedPaidAttempt

open BitSeedSelection.IntegerSchedule (mainTop)
open SmallFactorStreamedTrials (Input ret transform)
open BitDenseSeededWatchdog (collect)
open private mainLevel_eq from BitSeedSelection
open private slotSupport from BitPublicAttempt
open BitDenseSeededWatchdog (known exactForm auxAccepted)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)

set_option maxHeartbeats 3600000
set_option maxRecDepth 17000

def cutoff (N : ℕ) : ℕ := 2^mainTop N

theorem cutoff_eq {N : ℕ} (pos : 0<N) : cutoff N = PrintedSmallFactorPreliminary.cutoff N := by
  have top : mainTop N=FifthWindowCase.topBits N := mainLevel_eq pos 0
  simp only [cutoff,PrintedSmallFactorPreliminary.cutoff,top]

def pre (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N) :
    Input (Option (SmallFactorBranch.Divisor N)) :=
  match SmallFactorPreparation.power N with
  | some v => ret (some (PrintedSmallFactorPreliminary.powerFactor v))
  | none =>
    transform (BitScreenArithmeticGenusPrefix.run rh grh BitCantorBudgetedTrial.execute
      (cutoff N) N.size N N pos) (fun t => PrintedSmallFactorPreliminary.firstDivisor N (SmallPart.extract (cutoff N) t).1)

theorem pre_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N) :
    pre rh grh N pos = PrintedSmallFactorNativeStages.readInput rh grh N pos := by
  unfold pre PrintedSmallFactorNativeStages.readInput
  cases SmallFactorPreparation.power N with
  | some p => rfl
  | none =>
    rw [cutoff_eq pos,BitScreenArithmeticGenusPrefix.run_agrees rh grh BitCantorBudgetedTrial.execute
      (BitCantorBudgetedTrial.exact_trial rh grh),PrintedSmallFactorNativeStages.execute_eq]
    rfl

open LateOpenedFieldColumns (Seed)

theorem supports {k N n m : ℕ} [NeZero N] (ready : BitPublicAttempt.Ready k N)
    (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (test : ℕ→Bool) (correct : ∀p,test p=true↔p.Prime) {bits tail : List Bool}
    {p : RoughFieldProbeComposition.Records n m}
    (seen : RoughSourcedProbeCursor.initial (k:=k) test S T bits=some (.row p,tail)) :
    0<envSize (M N) ∧ 0<envSize (fieldHeight k N) := by
  obtain ⟨_,first,last⟩ := RoughSourcedProbeCursor.trace test S T seen
  obtain ⟨size,all⟩ := RoughSetupDataCursor.all_reached (RoughSourcedProbeCursor.auxiliary test T) N.size last
  have firstIndex : 0<p.2.length := size.symm ▸ ready.positiveBits
  obtain ⟨_,_,returned⟩ := all (p.2.get ⟨0,firstIndex⟩) (List.get_mem _ ⟨0,firstIndex⟩)
  exact ⟨slotSupport test correct S.base.form first,slotSupport test correct T.base.form returned⟩

def atDegrees {k N : ℕ} (ready : BitPublicAttempt.Ready k N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (A left prepare : ℕ) (bits : List Bool) (n m : ℕ)
    (hn : n=BitPublicAttempt.mainIndex N) (hm : m=BitPublicAttempt.auxiliaryIndex k N) : BitSeededFactor.Phase N :=
  letI := ready.neZero
  let test := NativeLiteralPrimeTest.test
  let correct := NativeLiteralPrimeTest.correct rh grh
  let S : Seed N n (M N) := hn.symm ▸ BitOrderedBaseSeed.mainSeed ready
  let T : Seed N m (fieldHeight k N) := hm.symm ▸ BitOrderedBaseSeed.auxiliarySeed ready
  BitNumericalSetupCursor.dispatch (k:=k) test S T pos none some bits fun p tail seen =>
    let has := supports ready S T test correct seen
    let cert := RoughSourcedProbeCursor.certify test correct S T
      ready.2.1 ready.positiveBits has.1 has.2 seen
    let D := RoughSourcedProbeCursor.data S T ready.2.1 ready.positiveBits has.1 has.2 ready.widths p cert
    collect S T ready.2.1 ready.positiveBits has.1 has.2 ready.widths rh grh p cert tail
      (fun probes table known form _ _ rest =>
        BitDenseSeededPaidTerminal.continued D probes table known form rh grh pos A left prepare rest)

private theorem atDegrees_eq {k N : ℕ} (ready : BitPublicAttempt.Ready k N)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) (A left prepare : ℕ)
    (bits : List Bool) (n m : ℕ) (hn : n=BitPublicAttempt.mainIndex N) (hm : m=BitPublicAttempt.auxiliaryIndex k N) :
    atDegrees ready rh grh pos A left prepare bits n m hn hm =
      atDegrees ready rh grh pos A left prepare bits _ _ rfl rfl := by
  subst n
  subst m
  rfl

open BitSeedSelection.IntegerSchedule in
/-- Compute both degrees with the integer schedule. The analytic indices occur only in proofs. -/
def afterReached {k N : ℕ} (ready : BitPublicAttempt.Ready k N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (A left prepare : ℕ) (bits : List Bool) : BitSeededFactor.Phase N :=
  atDegrees ready rh grh pos A left prepare bits (mainDegree N-2) (auxiliaryDegree k N-2)
    (congrArg (fun i : ℕ => i-2) (mainDegree_eq pos))
    (congrArg (fun i : ℕ => i-2) (auxiliaryDegree_eq (k:=k) pos))

def reachedFits {k N : ℕ} (ready : BitPublicAttempt.Ready k N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (A left prepare : ℕ) (bits : List Bool) : Prop :=
  letI := ready.neZero
  let test := NativeLiteralPrimeTest.test
  let correct := NativeLiteralPrimeTest.correct rh grh
  let S := BitOrderedBaseSeed.mainSeed ready
  let T := BitOrderedBaseSeed.auxiliarySeed ready
  ∀ p tail (seen : RoughSourcedProbeCursor.initial (k:=k) test S T bits=some (.row p,tail)),
    let has := supports ready S T test correct seen
    let cert := RoughSourcedProbeCursor.certify test correct S T
      ready.2.1 ready.positiveBits has.1 has.2 seen
    let D := RoughSourcedProbeCursor.data S T ready.2.1 ready.positiveBits has.1 has.2 ready.widths p cert
    BitDenseSeededWatchdog.fits S T ready.2.1 ready.positiveBits has.1 has.2 ready.widths rh grh p cert tail
      (fun probes table known form _ _ rest =>
        BitDenseSeededPaidTerminal.reachedFits D probes table known form rh grh pos A left prepare rest)

theorem afterReached_eq {k N : ℕ} (ready : BitPublicAttempt.Ready k N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (big : 16≤M N) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (A left prepare C d : ℕ) (bits : List Bool)
    (fit : reachedFits ready rh grh pos A left prepare bits) :
    afterReached ready rh grh pos A left prepare bits = (letI := ready.neZero
      BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
        (BitOrderedBaseSeed.mainSeed ready) (BitOrderedBaseSeed.auxiliarySeed ready)
        ready.2.1 ready.positiveBits env pool ready.widths rh grh C d bits) := by
  letI := ready.neZero
  rw [afterReached,atDegrees_eq]
  unfold atDegrees
  dsimp only
  refine (BitNumericalSetupCursor.dispatch_eq _ _ _ _ _ _ _ _).trans ?_
  unfold BitSeededFactor.run RoughSourcedProbeCursor.dispatch
  apply congrArg (RoughSourcedProbeCursor.dispatchReached (k:=k)
    (α:=Option (BitSeededFactor.Hit N)) NativeLiteralPrimeTest.test
    (BitOrderedBaseSeed.mainSeed ready) (BitOrderedBaseSeed.auxiliarySeed ready) none some bits)
  funext p tail seen
  apply BitDenseSeededWatchdog.collect_with_eq
  intro probes rest actual
  let S := BitOrderedBaseSeed.mainSeed ready
  let T := BitOrderedBaseSeed.auxiliarySeed ready
  have cert := RoughSourcedProbeCursor.certify NativeLiteralPrimeTest.test
    (NativeLiteralPrimeTest.correct rh grh) S T ready.2.1 ready.positiveBits env pool seen
  exact BitDenseSeededPaidTerminal.continued_eq _ probes _
    (known S T ready.2.1 ready.positiveBits env pool ready.widths p cert) _ rh grh pos
    (exactForm S T ready.2.1 ready.positiveBits env pool ready.widths p cert)
    (auxAccepted S T ready.2.1 ready.positiveBits env pool ready.widths p cert)
    A left prepare C d big rest (fit p tail seen probes rest actual)

def rough (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)
    (A left prepare : ℕ) (bits : List Bool) : BitSeededFactor.Phase N :=
  if yes : BitPublicAttempt.guard k N=true then
    afterReached (BitPublicAttempt.guard_iff.mp yes) rh grh pos A left prepare bits
  else some (none,bits)

def roughFits (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)
    (A left prepare : ℕ) (bits : List Bool) : Prop :=
  ∀ yes : BitPublicAttempt.guard k N=true,
    reachedFits (BitPublicAttempt.guard_iff.mp yes) rh grh pos A left prepare bits

noncomputable def rough_reference (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N)) (C d : ℕ) (bits : List Bool) : BitSeededFactor.Phase N :=
  if yes : BitPublicAttempt.guard k N=true then
    let ready := BitPublicAttempt.guard_iff.mp yes
    letI := ready.neZero
    BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
      (BitOrderedBaseSeed.mainSeed ready) (BitOrderedBaseSeed.auxiliarySeed ready)
      ready.2.1 ready.positiveBits env pool ready.widths rh grh C d bits
  else some (none,bits)

theorem rough_eq (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)
    (big : 16≤M N) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (A left prepare C d : ℕ) (bits : List Bool)
    (fit : roughFits k N rh grh pos A left prepare bits) :
    rough k N rh grh pos A left prepare bits = rough_reference k N rh grh env pool C d bits := by
  unfold rough rough_reference
  by_cases yes : BitPublicAttempt.guard k N=true
  · rw [dif_pos yes,dif_pos yes]
    exact afterReached_eq (BitPublicAttempt.guard_iff.mp yes) rh grh pos big env pool A left prepare C d bits (fit yes)
  · rw [dif_neg yes,dif_neg yes]

def run (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (A left prepare : ℕ)
    (bits : List Bool) : BitSeededFactor.Phase N :=
  if pos : 0<N then
    (pre rh grh N pos bits).bind fun (answer,tail) =>
      match answer with
      | some d => some (some d,tail)
      | none => rough k N rh grh pos A left prepare tail
  else some (none,bits)

noncomputable def reference (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N)) (C d : ℕ) (bits : List Bool) : BitSeededFactor.Phase N :=
  if pos : 0<N then
    (PrintedSmallFactorNativeStages.readInput rh grh N pos bits).bind fun (answer,tail) =>
      match answer with
      | some d => some (some d,tail)
      | none => rough_reference k N rh grh env pool C d tail
  else some (none,bits)

theorem run_eq (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (big : 16≤M N) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (A left prepare C d : ℕ) (bits : List Bool)
    (fit : ∀ (pos : 0<N) tail, pre rh grh N pos bits=some (none,tail) →
      roughFits k N rh grh pos A left prepare tail) :
    run k N rh grh A left prepare bits = reference k N rh grh env pool C d bits := by
  unfold run reference
  by_cases pos : 0<N
  · rw [dif_pos pos,dif_pos pos,← pre_eq rh grh N pos]
    cases outcome : pre rh grh N pos bits with
    | none => rfl
    | some hit =>
      obtain ⟨answer,tail⟩ := hit
      cases answer with
      | some divisor => rfl
      | none => exact rough_eq k N rh grh pos big env pool A left prepare C d tail (fit pos tail outcome)
  · rw [dif_neg pos,dif_neg pos]

private theorem score_nonnegative {N : ℕ} (ans : BitSeededFactor.Phase N) :
    0≤BitSeededSuccess.scoreRun ans := by
  unfold BitSeededSuccess.scoreRun
  cases BitSeededFactor.success ans with
  | none => exact le_rfl
  | some result =>
    obtain ⟨b,tail⟩ := result
    cases b <;> norm_num [AdaptiveClassDraw.score]

theorem success_transfer (k N L : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (big : 16≤M N) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (A left prepare C d : ℕ)
    (fit : ∀ bits, bits.length=L → 0<BitSeededSuccess.scoreRun (reference k N rh grh env pool C d bits) →
      ∀ (pos : 0<N) tail, pre rh grh N pos bits=some (none,tail) →
        roughFits k N rh grh pos A left prepare tail) :
    FairStoppedSuffix.Reader.uniform L (fun bits=>BitSeededSuccess.scoreRun (reference k N rh grh env pool C d bits)) ≤
      FairStoppedSuffix.Reader.uniform L (fun bits=>BitSeededSuccess.scoreRun (run k N rh grh A left prepare bits)) := by
  apply FairCursorLaw.uniform_mono
  intro bits length
  by_cases win : 0<BitSeededSuccess.scoreRun (reference k N rh grh env pool C d bits)
  · rw [run_eq k N rh grh big env pool A left prepare C d bits (fit bits length win)]
  · exact (le_of_not_gt win).trans (score_nonnegative _)

end BitDirectJoinedPaidAttempt

set_option linter.hashCommand false in
#print axioms BitDirectJoinedPaidAttempt.run_eq
