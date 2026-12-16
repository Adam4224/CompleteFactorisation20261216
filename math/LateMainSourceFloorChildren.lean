module

public import LateMainSourceFloorLink
public import LateMainSourceFloor
public import LatePrivatePhysicalSearchCode
import all LateInternalFloorChildren
import all LateInternalFloorTrial
import all LateMainSourceFloor

@[expose] public section

/-! Astra 6.2. Bind the arithmetic decoder to the real top source and its
actual recursively drawn child tapes. No descendant is sampled before
the cached verified attempt asks for it. -/

noncomputable section
namespace LateMainSourceFloorRecursion

open Filter Finset FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth childCeiling levelBits)
open LateInternalGeometry (lower upper)
open MainRoutedSchedule (route)
open LateInternalRecursiveMachine (FamilyTape legal)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open MainInternalRecursiveExecution (Recognizers)
open MainParentChildIncidences (tapeForm)
open FifthSourceIncidence (pointSlope)
open FifthPrintedGateWiring (rationalArgument algebraicArgument)
open FifthPrintedStoppedSource (rawFromInverse rawInverse)
open FifthRecursiveSourceTransaction (point search)
open LateSourceCommonQuota (domain)
open LateMainSourceSearch (Address RatCoins AlgCoins code)
open LatePrivatePhysicalSearch (Coins)
open LateInternalRecursiveMachine (keyAt)
open private liftTape unpack from LateInternalFloorTrial
open private mapped from LateMainSourceFloor
open private loop_mapped from LateInternalFloorChildren
open scoped Classical
set_option maxRecDepth 26500
set_option maxHeartbeats 6500000

theorem childPermutation (k N : ℕ) (i : Fin 5) (n p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    {C : Type} (old new : ∀q : ℕ,ZMod q→C→Outcome N Word) (E : Equiv.Perm C)
    (transport : ∀q s bits,new q s bits=old q s (E bits)) :
    ∃ P : Equiv.Perm (Address k N i p Q r C),∀ bits,
      LateMainSourceSearch.run k N i n p Q r f xs fieldBad new bits =
      LateMainSourceSearch.run k N i n p Q r f xs fieldBad old (P bits) := by
  let d:=rawFromInverse (LateMainSourceSearch.rawTapeInverse k N) N
  let B:=RoutedSourceTransaction.RankBlock (domain k N i p Q r) (RatCoins N) (AlgCoins k N i) (Tape C (N.size+1))
  let P : Equiv.Perm B := Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (liftTape E (N.size+1))))
  let original:=code k N i n p Q r f xs fieldBad old
  let arithmetic:=code k N i n p Q r f xs fieldBad new
  have localEq (h : Unit) (x : B) : RoutedSourceTransaction.trial arithmetic h x =
      RoutedSourceTransaction.trial original h (P x) := by
    have shaped : P x=(x.1,x.2.1,x.2.2.1,liftTape E (N.size+1) x.2.2.2) := rfl
    unfold RoutedSourceTransaction.trial
    simp only [shaped,Prod.fst,Prod.snd]
    cases FifthOwnRawSearch.ranks (domain k N i p Q r) x.1 with
    | none => rfl
    | some v =>
      have cont : (fun alg=>arithmetic.cont h v x.2.1 x.2.2.1 alg x.2.2.2)=
          (fun alg=>original.cont h v x.2.1 x.2.2.1 alg (liftTape E (N.size+1) x.2.2.2)) := by
        funext alg
        exact loop_mapped E (fun (_ : Unit) q coin=>((),old q (pointSlope q v) coin))
          (fun (_ : Unit) q coin=>((),new q (pointSlope q v) coin))
          (fun _ q coin=>congrArg (fun w=>((),w)) (transport q (pointSlope q v) coin))
          (N.size+1) (MainInternalChildLoop.ordered (LatePrivateCutoffs.base k N) fieldBad alg.factors) x.2.2.2 ()
      have rat : arithmetic.rational h v x.2.1=original.rational h v x.2.1 := rfl
      have alg : arithmetic.algebraic h v x.2.1 x.2.2.1=original.algebraic h v x.2.1 x.2.2.1 := rfl
      have oldState : original.resume h (x.1,x.2.1,x.2.2.1,liftTape E (N.size+1) x.2.2.2)=() :=
        Subsingleton.elim _ _
      have newState : arithmetic.resume h x=() := Subsingleton.elim _ _
      simp only [Option.elim,rat,alg,oldState,newState,cont]
  refine ⟨liftTape P d,fun bits=>?_⟩
  unfold LateMainSourceSearch.run RoutedSourceTransaction.run RoutedSourceTransaction.search
  change _=(search (RoutedSourceTransaction.trial original)
    (MainInternalFreshTape.toList d (liftTape P d bits)) _ _ ()).2
  rw [unpack]
  exact congrArg Prod.snd (mapped P _ _ localEq _ _ _ ())

end LateMainSourceFloorRecursion
