module

public import BitXUncutPublic
public import BitXSetup

@[expose] public section

/-! Value of the uncut numerical attempt on finite words. The preliminary
win does not depend on any support condition. Reaching setup uses the two
integer degrees and derives support from the returned packets themselves. -/
namespace BitXUncut

open BitDirectJoinedPaidAttempt (pre pre_eq reference rough_reference)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open LateOpenedFieldColumns (Seed)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000

def atDegrees {k N : ℕ} (ready : BitPublicAttempt.Ready k N)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) (bits : List Bool)
    (n m : ℕ) (hn : n=BitPublicAttempt.mainIndex N) (hm : m=BitPublicAttempt.auxiliaryIndex k N) :
    BitSeededFactor.Phase N :=
  letI := ready.neZero
  let test := NativeLiteralPrimeTest.test
  let correct := NativeLiteralPrimeTest.correct rh grh
  let S : Seed N n (M N) := hn.symm ▸ BitOrderedBaseSeed.mainSeed ready
  let T : Seed N m (fieldHeight k N) := hm.symm ▸ BitOrderedBaseSeed.auxiliarySeed ready
  BitNumericalSetupCursor.dispatch (k:=k) test S T pos none some bits fun p tail seen =>
    let has := BitXSetup.reachedSupports ready S T test correct seen
    let cert := RoughSourcedProbeCursor.certify test correct S T
      ready.2.1 ready.positiveBits has.1 has.2 seen
    let D := RoughSourcedProbeCursor.data S T ready.2.1 ready.positiveBits has.1 has.2 ready.widths p cert
    (BitChargedSetup.charged S T ready.2.1 ready.positiveBits has.1 has.2 ready.widths rh grh p cert 0 tail
      (fun probes table sound form _ _ rest =>
        continued D probes rh grh table sound form pos rest)).1

private theorem atDegrees_eq {k N : ℕ} (ready : BitPublicAttempt.Ready k N)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) (bits : List Bool) (n m : ℕ)
    (hn : n=BitPublicAttempt.mainIndex N) (hm : m=BitPublicAttempt.auxiliaryIndex k N) :
    atDegrees ready rh grh pos bits n m hn hm = atDegrees ready rh grh pos bits _ _ rfl rfl := by
  subst n
  subst m
  rfl

open BitSeedSelection.IntegerSchedule in
def afterReached {k N : ℕ} (ready : BitPublicAttempt.Ready k N) (rh : RiemannHypothesis)
    (grh : CharacterAbel.GRH) (pos : 0<N) (bits : List Bool) : BitSeededFactor.Phase N :=
  atDegrees ready rh grh pos bits (mainDegree N-2) (auxiliaryDegree k N-2)
    (congrArg (fun i : ℕ => i-2) (mainDegree_eq pos))
    (congrArg (fun i : ℕ => i-2) (auxiliaryDegree_eq (k:=k) pos))

theorem afterReached_eq {k N : ℕ} (ready : BitPublicAttempt.Ready k N)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)
    (big : 16≤M N) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (C d : ℕ) (bits : List Bool) :
    afterReached ready rh grh pos bits = (letI := ready.neZero
      BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
        (BitOrderedBaseSeed.mainSeed ready) (BitOrderedBaseSeed.auxiliarySeed ready)
        ready.2.1 ready.positiveBits env pool ready.widths rh grh C d bits) := by
  let _ := ready.neZero
  rw [afterReached,atDegrees_eq]
  unfold atDegrees
  dsimp only
  refine (BitNumericalSetupCursor.dispatch_eq _ _ _ _ _ _ _ _).trans ?_
  unfold BitSeededFactor.run RoughSourcedProbeCursor.dispatch
  apply congrArg (RoughSourcedProbeCursor.dispatchReached (k:=k)
    (α:=Option (BitSeededFactor.Hit N)) NativeLiteralPrimeTest.test
    (BitOrderedBaseSeed.mainSeed ready) (BitOrderedBaseSeed.auxiliarySeed ready) none some bits)
  funext p tail seen
  apply BitXSetup.charged_with_eq
  intro probes table sound form same rows rest
  exact continued_eq _ probes rh grh table sound form pos same rows C d big rest

def rough (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)
    (bits : List Bool) : BitSeededFactor.Phase N :=
  if yes : BitPublicAttempt.guard k N=true then
    afterReached (BitPublicAttempt.guard_iff.mp yes) rh grh pos bits
  else some (none,bits)

theorem rough_eq (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)
    (big : 16≤M N) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (C d : ℕ) (bits : List Bool) :
    rough k N rh grh pos bits = rough_reference k N rh grh env pool C d bits := by
  unfold rough rough_reference
  by_cases yes : BitPublicAttempt.guard k N=true
  · rw [dite_eq_left yes,dite_eq_left yes]
    exact afterReached_eq (BitPublicAttempt.guard_iff.mp yes) rh grh pos big env pool C d bits
  · rw [dite_eq_right yes,dite_eq_right yes]

def run (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (bits : List Bool) : BitSeededFactor.Phase N :=
  if pos : 0<N then
    (pre rh grh N pos bits).bind fun (answer,tail) =>
      match answer with
      | some d => some (some d,tail)
      | none => rough k N rh grh pos tail
  else some (none,bits)

theorem preliminary (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)
    {bits tail : List Bool} {d : SmallFactorBranch.Divisor N}
    (hit : PrintedSmallFactorNativeStages.readInput rh grh N pos bits=some (some d,tail)) :
    run k N rh grh bits = some (some d,tail) := by
  rw [run,dite_eq_left pos,pre_eq,hit]
  rfl

theorem run_eq (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (big : 16≤M N) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (C d : ℕ) (bits : List Bool) :
    run k N rh grh bits = reference k N rh grh env pool C d bits := by
  unfold run reference
  by_cases pos : 0<N
  · rw [dite_eq_left pos,dite_eq_left pos,pre_eq]
    cases PrintedSmallFactorNativeStages.readInput rh grh N pos bits with
    | none => rfl
    | some hit =>
      obtain ⟨answer,tail⟩ := hit
      cases answer with
      | some divisor => rfl
      | none => exact rough_eq k N rh grh pos big env pool C d tail
  · rw [dite_eq_right pos,dite_eq_right pos]

end BitXUncut

set_option linter.hashCommand false in
#print axioms BitXUncut.preliminary
set_option linter.hashCommand false in
#print axioms BitXUncut.run_eq
