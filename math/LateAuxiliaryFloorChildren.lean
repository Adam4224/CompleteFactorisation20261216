module

public import LateAuxiliaryFloorRank
public import LateInternalFloorChildren
import all LateInternalFloorChildren
import all LateInternalFloorTrial
import all LateMainSourceFloor

@[expose] public section

/-! Astra 6.2. Relabel deferred child blocks while preserving the
first failed child, first returned divisor and full ordered word. -/
noncomputable section
namespace LateAuxiliaryFloorChildren
open Finset FifthIncoming FifthPrintedStoppedSource
open LateAuxiliarySchedule LateAuxiliaryExecutedFrame
open LateAuxiliaryRawQuota (inverse)
open AuxiliaryExecutedFrame (Mode restore dispatchChild)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open LateAuxiliaryFloorRank (D Block)
open private liftTape unpack from LateInternalFloorTrial
open private mapped from LateMainSourceFloor
open private loop_mapped from LateInternalFloorChildren
open scoped Classical
set_option maxHeartbeats 11500000
set_option maxRecDepth 25000

theorem frame (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ)
    {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) {C : Type}
    (new old : (q : ℕ)→ZMod q→C→Outcome N Word)
    (E : Equiv.Perm C) (transport : ∀q s t,new q s t=old q s (E t))
    (pp : 0<m.prime) (hQ : Q∈fieldPrimes (fieldHeight j N)) (hr : r∈offsets (fieldHeight j N))
    (fit : 16≤fieldHeight j N*widthAt j R N) :
    ∃ perm : Equiv.Perm (FrameTape j N R (D j N R m Q r) C),∀bits,
      LateAuxiliaryFloorRank.run j N R m Q r F bad new bits =
      LateAuxiliaryExecutedFrame.run j N R m Q r (D j N R m Q r) F bad old (perm bits) := by
  obtain ⟨rank,agree⟩:= LateAuxiliaryFloorRank.coupled j N R m Q r F bad new pp hQ hr fit
  let depth:=rawFromInverse (inverse j N) N
  let P : Equiv.Perm (Block j N R m Q r C) := Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (liftTape E (N.size+1))))
  let A:=code j N R m Q r (D j N R m Q r) F bad new
  let B:=code j N R m Q r (D j N R m Q r) F bad old
  have step (h : Unit) (b : Block j N R m Q r C) :
      RoutedSourceTransaction.trial A h b=RoutedSourceTransaction.trial B h (P b) := by
    have form : P b=(b.1,b.2.1,b.2.2.1,liftTape E (N.size+1) b.2.2.2) := rfl
    unfold RoutedSourceTransaction.trial
    simp only [form,Prod.fst,Prod.snd]
    cases FifthOwnRawSearch.ranks (D j N R m Q r) b.1 with
    | none => rfl
    | some v =>
      have cont : (fun alg=>A.cont h v b.2.1 b.2.2.1 alg b.2.2.2)=
          (fun alg=>B.cont h v b.2.1 b.2.2.1 alg (liftTape E (N.size+1) b.2.2.2)) := by
        funext alg
        exact loop_mapped E (dispatchChild old v) (dispatchChild new v)
          (fun _ q coin=>congrArg (fun w=>((),w)) (transport q _ coin)) (N.size+1)
          (MainInternalChildLoop.ordered (baseCut j N) bad alg.factors) b.2.2.2 ()
      have rat : A.rational h v b.2.1=B.rational h v b.2.1 := rfl
      have alg : A.algebraic h v b.2.1 b.2.2.1=B.algebraic h v b.2.1 b.2.2.1 := rfl
      have nst : A.resume h b=() := rfl
      have ost : B.resume h (b.1,b.2.1,b.2.2.1,liftTape E (N.size+1) b.2.2.2)=() := rfl
      simp only [Option.elim,rat,alg,nst,ost,cont]
  refine ⟨rank.trans (liftTape P depth),fun bits=>?_⟩
  rw [agree]
  unfold LateAuxiliaryExecutedFrame.run RoutedSourceTransaction.run RoutedSourceTransaction.search
  change _=restore m (FifthRecursiveSourceTransaction.search (RoutedSourceTransaction.trial B)
    (MainInternalFreshTape.toList depth (liftTape P depth (rank bits))) _ _ ()).2
  rw [unpack]
  exact congrArg (fun z : Unit×Outcome N Word=>restore m z.2) (mapped P _ _ step _ _ _ ())

end LateAuxiliaryFloorChildren
set_option linter.hashCommand false in
#print axioms LateAuxiliaryFloorChildren.frame
