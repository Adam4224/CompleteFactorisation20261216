module

public import BitYExecuteInput
public import BitYExecuteUnique

@[expose] public section

/-! Attach the source relations to the same two seed values which
already have coefficient prices. -/
namespace BitYExecute
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitYReaders (Reads Reply Tags somePair)
open BitXCode (index)
open BitYBaseCalls (Coefficients)
open BitYArithmetic (primeCode)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 10500000
open BitYSetup (get Produced RSeed)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open RoughFieldProbeComposition (Records)
open NativeLiteralPrimeTest (test)
open BitYVisits (unique reached)

open BitYBaseCalls (c e)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree mainDegree_eq auxiliaryDegree_eq)
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)

variable {k N n m : ℕ} {ρ x y : T}

theorem main_seed (ready : Ready k N) (eq : n=mainIndex N)
    (hk : get ρ 11 = num k) (hn : get ρ 10 = num N) (h : Eval (fstSeed c e) ρ x) :
    ∃ S : Seed N n (M N), RSeed N n (M N) S x := by
  subst n
  have a : Realizes RN k (index 11) ρ := ⟨_,(idx 11 _ hk).value,rfl⟩
  have b : Realizes RN N (index 10) ρ := ⟨_,(idx 10 _ hn).value,rfl⟩
  obtain ⟨u,v,t⟩ := (((YPrograms.correct.BitOrderedBaseSeed.mainSeed ρ).app a).app b).app
    (erased ready ρ)
  rw [BitYProbeCount.evaluation_unique v h] at t
  exact ⟨BitOrderedBaseSeed.mainSeed ready,t⟩

theorem aux_seed (ready : Ready k N) (eq : m=auxiliaryIndex k N)
    (hk : get ρ 12 = num k) (hn : get ρ 11 = num N) (h : Eval (sndSeed c e) ρ y) :
    ∃ U : Seed N m (fieldHeight k N), RSeed N m (fieldHeight k N) U y := by
  subst m
  have a : Realizes RN k (index 12) ρ := ⟨_,(idx 12 _ hk).value,rfl⟩
  have b : Realizes RN N (index 11) ρ := ⟨_,(idx 11 _ hn).value,rfl⟩
  obtain ⟨u,v,t⟩ := (((YPrograms.correct.BitOrderedBaseSeed.auxiliarySeed ρ).app a).app b).app
    (erased ready ρ)
  rw [BitYProbeCount.evaluation_unique v h] at t
  exact ⟨BitOrderedBaseSeed.auxiliarySeed ready,t⟩

noncomputable def raw (k N : ℕ) (w : List Bool) (ρ : T) :=
  (env c e program k N w ρ).left.right

theorem actual_input (k N : ℕ) (w : List Bool) (ρ x y : T) :
    Input k N (mainDegree N-2) (auxiliaryDegree k N-2) (raw k N w ρ) x y w
      (outer compute hook (loaded k N w ρ x y)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end BitYExecute
#print axioms BitYExecute.main_seed
#print axioms BitYExecute.aux_seed
#print axioms BitYExecute.actual_input
