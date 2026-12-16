module

public import BitPrivateRecursiveInput
public import BitPrivateBandTest
public import PrivateFactorSearchLoop

@[expose] public section

/-! Route one reached source prime and descend through its children on
the same suffix. The initialized integer schedule supplies the cutoffs. -/
namespace BitPrivateSinglePrime

open FairStoppedSuffix FairStoppedSuffix.Reader
open SmallFactorStreamedTrials (Input transform)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open AuxiliaryExecutedCounters (Calls)
open BitScreenArithmeticGenusPrefix (Trial ExactTrial)
open BitPrivateRecursiveInput (Schedule FieldReady)
set_option maxHeartbeats 1350000
set_option maxRecDepth 6500

def slot (N p : ℕ) : Fin 5 :=
  if NativeLiteralPrimeTest.test p then
    if BitPrivateBandTest.member N 0 p then 0 else
    if BitPrivateBandTest.member N 1 p then 1 else
    if BitPrivateBandTest.member N 2 p then 2 else
    if BitPrivateBandTest.member N 3 p then 3 else 4
  else 4

theorem slot_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (pos : 0 < N)
    (p : ℕ) : slot N p = PrivateFactorSearchLoop.slot N p := by
  by_cases prime : p.Prime
  · simp only [slot, PrivateFactorSearchLoop.slot, if_pos ((NativeLiteralPrimeTest.correct rh grh p).mpr prime),
      ←BitPrivateBandTest.member_iff pos prime]
  · have ntest := fun yes => prime ((NativeLiteralPrimeTest.correct rh grh p).mp yes)
    have ntag (j : Fin 5) : ¬ MainRoutedSchedule.Tagged N j p := fun ht => prime ht.1
    simp only [slot, PrivateFactorSearchLoop.slot, if_neg ntest, if_neg (ntag _)]

def source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N p Q r : ℕ) (i : Fin 5) (top : BitPrivateTopInput.Params) (sched : Schedule)
    {n : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) :
    Input (Calls × Outcome N Word) :=
  let F := MainParentChildIncidences.tapeForm Q r f xs
  BitPrivateTopInput.run rh grh genus N p Q r top f xs bad fun q s w =>
    BitPrivateRecursiveInput.launch rh grh genus N Q r sched F bad N.size.size
      (MainRoutedSchedule.route i) q s w

theorem source_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (ready : FieldReady k N Q r) (pp : 0 < p) :
    source rh grh genus N p Q r i (BitPrivateTopInput.reference k N i)
      (BitPrivateRecursiveInput.reference k N) f xs bad =
      (ReachedInternalDescentDraft.source rh grh k N i n p Q r f xs bad).read := by
  let F := MainParentChildIncidences.tapeForm Q r f xs
  let child (q : ℕ) (s : ZMod q) := ReachedInternalDescentDraft.launch rh grh k N n Q r F bad
    N.size.size (MainRoutedSchedule.route i) q s
  have same : (fun q (s : ZMod q) w =>
      BitPrivateRecursiveInput.launch rh grh genus N Q r (BitPrivateRecursiveInput.reference k N) F bad
        N.size.size (MainRoutedSchedule.route i) q s w) = fun q s => (child q s).read := by
    funext q s
    exact BitPrivateRecursiveInput.launch_eq rh grh genus law k N n Q r F bad ready _ _ q s
  dsimp only [source]
  rw [←show F = MainParentChildIncidences.tapeForm Q r f xs from rfl, same]
  exact BitPrivateTopInput.run_eq rh grh genus law k N i n p Q r f xs bad child pp
    ready.1 ready.2.1 (ready.2.2 _)

def single (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N Q r : ℕ) (top : Fin 5 → BitPrivateTopInput.Params) (sched : Schedule)
    {n : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (p : ℕ) :
    Input (Outcome N Word) :=
  let i := slot N p
  transform (source rh grh genus N p Q r i (top i) sched f xs bad) Prod.snd

theorem single_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (ready : FieldReady k N Q r) (pos : 0 < N) (p : ℕ) (pp : 0 < p)
    (w : List Bool) :
    single rh grh genus N Q r (BitPrivateTopInput.reference k N) (BitPrivateRecursiveInput.reference k N)
      f xs bad p w = ((ReachedInternalDescentDraft.source rh grh k N (PrivateFactorSearchLoop.slot N p)
        n p Q r f xs bad).read w).map (fun z => (z.1.2,z.2)) := by
  dsimp only [single]
  rw [slot_eq rh grh pos, source_eq rh grh genus law k N _ n p Q r f xs bad ready pp]
  unfold transform SmallFactorStreamedTrials.thenRead
  cases (ReachedInternalDescentDraft.source rh grh k N (PrivateFactorSearchLoop.slot N p) n p Q r f xs bad).read w
    with
  | none => rfl
  | some z => rcases z with ⟨⟨_, _⟩, _⟩; rfl

end BitPrivateSinglePrime

set_option linter.hashCommand false in
#print axioms BitPrivateSinglePrime.single_eq
