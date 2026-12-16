module

public import BitTapeOpeningCode

@[expose] public section

noncomputable section
namespace BitTape.Opening
open BitXCode BitYCost
open BitYSeedBuild (primary secondary closure)
open BitYBaseCalls (c e)
open BitYSeed (fast_mainDegree fast_auxiliaryDegree unary_count binary_count)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree mainDegree_eq auxiliaryDegree_eq)
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open BitYArithmetic (primeCode)
open BitYSetup (RSeed)
open NativeLiteralPrimeTest (test)
open BitOrderedBaseSeed (mainSeed auxiliarySeed)
open MainInternalChildLoop (Outcome)
open FairStoppedSuffix (Reader)
open RoughFieldProbeComposition (Records)
set_option maxHeartbeats 7000000
set_option maxRecDepth 34000
set_option synthInstance.maxSize 20000
variable {k N : ℕ} {w t : List Bool}

variable [NeZero N] (r : Ready k N)

abbrev record (k N : ℕ) := Records (mainIndex N) (auxiliaryIndex k N)
def reader := RoughSetupDataCursor.reader (k:=k) test (mainSeed r) (auxiliarySeed r)
theorem reads (w : List Bool) : (reader r).read w =
    BitNumericalSetupCursor.run (k:=k) test (mainSeed r) (auxiliarySeed r) w := by
  rw [BitNumericalSetupCursor.run_eq _ _ _ (NeZero.pos N)]
  exact RoughSetupDataCursor.read_eq _ _ _ _

abbrev Result (k N : ℕ) :=
  RO (RP (BitYSetup.Field.OutcomeR N (BitYSetup.Assembled (mainIndex N) (auxiliaryIndex k N))) (RL RB))

theorem receipt (w : List Bool) :
    ∃ v, Within parser (env k N w) v (bill k N) ∧ Result k N ((reader r).read w) v := by
  let ρ := env k N w
  have hk : Within key ρ (num k) 4 := key_read
  have hn : Within base ρ (num N) 4 := base_read
  have a : Realizes RN k key ρ := ⟨_,hk.value,rfl⟩
  have b : Realizes RN N base ρ := ⟨_,hn.value,rfl⟩
  have l : Realizes RN (mainIndex N) deg ρ := by
    have u := BitYDispatch.takeTwo (unary_count fast_mainDegree hn)
    rw [mainDegree_eq (NeZero.pos N)] at u
    exact ⟨_,u.value,rfl⟩
  have d : Realizes RN (auxiliaryIndex k N) aux ρ := by
    have u := BitYDispatch.takeTwo (binary_count fast_auxiliaryDegree hk hn)
    rw [auxiliaryDegree_eq (NeZero.pos N)] at u
    exact ⟨_,u.value,rfl⟩
  have x := (((YPrograms.correct.BitOrderedBaseSeed.mainSeed ρ).app a).app b).app (erased r ρ)
  have y := (((YPrograms.correct.BitOrderedBaseSeed.auxiliarySeed ρ).app a).app b).app (erased r ρ)
  have bits : Within (.snd .arg) ρ (.bits w) 3 := Within.arg.right
  have g : Realizes (RL RB) w (.snd .arg) ρ := ⟨_,bits.value,bool_bits w⟩
  have nz := erased (inferInstance : NeZero N) ρ
  have p := YPrograms.correct.NativeLiteralPrimeTest.test ρ
  obtain ⟨v,t,s⟩ := (((((((((BitYSetup.strong ρ).app a).app b).app l).app d).app nz).app p).app x).app y).app g
  obtain ⟨u,h⟩ := paid k N w
  have eq : v=u := BitYProbeCount.evaluation_unique t h.value
  subst u
  rw [reads]
  exact ⟨v,h,s⟩

theorem parses : Observe.Parses (reader r) parser (head k N) (bill k N) := by
  intro w
  obtain ⟨v,h,s⟩ := receipt r w
  refine ⟨v,h,?_⟩
  cases e : (reader r).read w with
  | none =>
    rw [e] at s
    exact iff_of_true s rfl
  | some z =>
    rw [e] at s
    obtain ⟨u,rfl,_⟩ := s
    simp

end BitTape.Opening
#print axioms BitTape.Opening.parses
