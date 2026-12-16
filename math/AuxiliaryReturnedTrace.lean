module

public import AuxiliaryExecutedTree
public import RoutedSourceSignedProduct

@[expose] public section

/-! Astra 6.2. A returned auxiliary word comes from the same checked
rank and factor reports as the counters, and from the recursively
returned words in the verified child list. -/
noncomputable section
namespace AuxiliaryReturnedTrace
open Finset AuxiliaryExecutedFrame AuxiliaryPrintedProfile
open FifthPrintedStoppedSource (Point)
open FifthPrintedGateWiring (accepts rawChecks decodedInDomain)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome ordered)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem frame {N n : ℕ} (R : Row) (m : Mode) (Q r : ℕ) (D : Finset Point)
    (F : FieldIncidences.Form n) (bad : ℤ) {C : Type}
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word)
    (bits : FrameTape N R D C) (W : Word)
    (ret : AuxiliaryExecutedFrame.run N R m Q r D F bad descend bits=.row W) :
    ∃ (v : Point) (rat alg : SmallPart.Factors) (ws : List Word),
      v∈D ∧ rawChecks v ∧
      accepts (baseCap N) (AuxiliaryExecutedArguments.rational m.tag Q r v) rat ∧
      accepts (childCap R N) (AuxiliaryExecutedArguments.algebraic m.parent F v) alg ∧
      W=restoreHead m (⟨m.prime,v,rat,alg⟩::ws.flatten) ∧
      List.Forall₂
        (fun q w=>∃ tape,descend q (FifthSourceIncidence.pointSlope q v) tape=.row w)
        (ordered (baseCap N) bad alg) ws := by
  let S := code N R m Q r D F bad descend
  let iv := AuxiliaryStoppedQuota.inverse N
  have H : restore m (RoutedSourceTransaction.run S iv (tapeInverse N) bits ()).2=.row W := ret
  cases o : (RoutedSourceTransaction.run S iv (tapeInverse N) bits ()).2 with
  | failed => simp only [o,restore] at H; cases H
  | factor d proof => simp only [o,restore] at H; cases H
  | row V =>
    have eq : W=restoreHead m V := by
      exact (Outcome.row.inj (by simpa only [o,restore] using H)).symm
    unfold RoutedSourceTransaction.run RoutedSourceTransaction.search at o
    obtain ⟨h,b,_,hit⟩ := RoutedSourceSignedProduct.stepRow _ _ _ _ _ _ o
    cases h
    obtain ⟨v,ws,read,checks,rv,av,continued,shape⟩ :=
      RoutedSourceSignedProduct.reached (N:=N) (p:=m.prime) (y:=baseCap N) (Y:=childCap R N)
        (D:=D) (a:=AuxiliaryExecutedArguments.rational m.tag Q r)
        (b:=AuxiliaryExecutedArguments.algebraic m.parent F) S () b V hit
    let rat := (S.rational () v b.2.1).factors
    let alg := (S.algebraic () v b.2.1 b.2.2.1).factors
    let ds := dispatchChild descend v
    have traced := MainReturnedWord.childRows ds (N.size+1) (ordered (baseCap N) bad alg) b.2.2.2 () ws continued
    have facts : List.Forall₂
        (fun q w=>∃ tape,descend q (FifthSourceIncidence.pointSlope q v) tape=.row w)
        (ordered (baseCap N) bad alg) ws := by
      refine List.Forall₂.imp ?_ traced
      intro q w h
      obtain ⟨_,tape,ret⟩ := h
      exact ⟨tape,ret⟩
    exact ⟨v,rat,alg,ws,decodedInDomain read,checks,rv,av,eq.trans (congrArg (restoreHead m) shape),facts⟩

theorem everyJoined {α β : Type*} {xs : List α} {ys : List (List β)}
    (rel : α→List β→Prop) (paired : List.Forall₂ rel xs ys) (P : β→Prop)
    (all : ∀x∈xs,∀w,rel x w → ∀a∈w,P a) (a : β) (mem : a∈ys.flatten) : P a := by
  induction paired with
  | nil => simp at mem
  | @cons i w xs ws yes _ ih =>
    rw [List.flatten_cons] at mem
    rcases List.mem_append.mp mem with found | remaining
    · exact all i (List.mem_cons_self) w yes a found
    · exact ih (fun x hx=>all x (List.mem_cons_of_mem _ hx)) remaining

end AuxiliaryReturnedTrace
#print axioms AuxiliaryReturnedTrace.frame
#print axioms AuxiliaryReturnedTrace.everyJoined
