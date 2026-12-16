module

public import RoutedSourceSignedProduct
public import RoutedPhysicalSearch
public import FifthSourcePublicRow

@[expose] public section

/-! Astra 6.2. The actual routed source and its executed descendants have
the checked norm reports and cancel all good above-base slope columns. -/
noncomputable section
namespace RoutedPhysicalReturnedParity
open Filter Finset FifthWindowCase FifthIncoming FifthOwnRationalPopulation MainRoutedSchedule
open FifthPrintedStoppedSource (Point)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome ordered orderedEntry)
open MainInternalRecursiveExecution (Recognizers)
open FifthPrintedGateWiring (accepts rawChecks rationalArgument algebraicArgument decodedInDomain)
open MainParentChildIncidences (tapeForm)

open MainInternalRational (internalWidth)
open MainActualDescentDepth (step)
open MainReturnedNormFactors (ValidNorm internalNorm)
open MainWordIdealParity (word atom cancelChildren)
open FifthSourcePublicRow (publicColumn numericalColumn numericalColumn_eq columnsOfReturned)
open FifthSourceIncidence (pointSlope)
open RoutedNumericalReports (code Children)
open RoutedExecutedChildren (start)
open OriginalMainLocalCount (fieldForm)
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

private theorem foreachChild {A B : Type*} {P Q : A→B→Prop} {xs : List A} {ys : List B}
    (tr : List.Forall₂ P xs ys) (each : ∀x∈xs,∀y,P x y→Q x y) : List.Forall₂ Q xs ys := by
  induction tr with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons (each _ (List.mem_cons_self) _ first)
      (ih (fun x h y p=>each x (List.mem_cons_of_mem _ h) y p))

abbrev TrialTape (N : ℕ) (j : Fin 5) (p Q r : ℕ) :=
  RoutedSourceTransaction.RankBlock (MainRoutedRaw.domain N j p Q r)
    (MainExecutedGateJoin.RatCoins N) (MainExecutedAlgebraicGate.Coins N) (Children N Q r j)

theorem trial {N n : ℕ} (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) (bits : TrialTape N j p Q r) (W : Word)
    (returned : (RoutedSourceTransaction.trial (code N n p Q r j f xs fieldBad) () bits).outcome=.row W) :
    ∀q : ℕ,q.Prime → 2^baseBits N<q → ¬(q:ℤ)∣fieldBad → ∀s : ZMod q,word W q s=0 := by
  let S := code N n p Q r j f xs fieldBad
  obtain ⟨v,words,_rank,_checks,_rat,_algGood,complete,shape⟩ :=
    RoutedSourceSignedProduct.reached (N:=N) (p:=p) (y:=rationalCutoff N) (Y:=childCeiling N j)
      (D:=MainRoutedRaw.domain N j p Q r) (a:=rationalArgument p Q r)
      (b:=algebraicArgument n Q r f xs) S () bits W returned
  let F := tapeForm Q r f xs
  let R := FifthExecutedRecognition.internal N n Q r F
  let fs := (S.algebraic () v bits.2.1 bits.2.2.1).factors
  let qs := ordered (2^baseBits N) fieldBad fs
  let down := fun z q=>RoutedExecutedDescendants.dispatch j R fieldBad z q (pointSlope q v)
  have ret : (RoutedExecutedDescendants.run j R fieldBad v fs () bits.2.2.2).2=.row words := complete
  have tr := MainReturnedWord.childRows down (childCeiling N j) qs bits.2.2.2 () words ret
  intro q prime above good s
  have parity : List.Forall₂ (fun l W=>word W q s=if l=q ∧ pointSlope q v=s then 1 else 0) qs words := by
    refine foreachChild tr ?_
    intro l mem w seen
    obtain ⟨k,coins,run⟩ := seen
    have parentHigh := (orderedEntry mem).1
    dsimp only [down,RoutedExecutedDescendants.dispatch] at run
    split at run
    · rename_i live
      let key := MainInternalRecursiveEntry.key N l live.1 live.2 (pointSlope l v)
      have boundary := MainReturnedIdealParity.internalParity (N:=N) (n:=n) (Q:=Q) (r:=r) (F:=F)
        (H:=Unit) (GR:=MainExecutedGateJoin.RatCoins N) (GA:=MainExecutedAlgebraicGate.Coins N)
        R fieldBad prime above good s N.size.size (start N j) key coins k w parentHigh run
      by_cases same : l=q
      · subst l
        letI : NeZero q := ⟨prime.ne_zero⟩
        simpa only [MainReturnedIdealParity.boundary,key,MainInternalRecursiveEntry.key,ZMod.natCast_zmod_val] using boundary
      · simpa only [MainReturnedIdealParity.boundary,key,MainInternalRecursiveEntry.key,same,false_and,if_false] using boundary
    · contradiction
  rw [shape]
  simp only [word,List.map_cons,List.sum_cons,atom]
  exact cancelChildren (2^baseBits N) q fieldBad v fs s above good words parity


theorem physical {N n : ℕ} (A : OriginalMainLocalCount.BaseFamily N n)
    (j : Fin 5) (p Q r : ℕ) (xs : List (Option ℤ)) (fieldBad : ℤ) (reserve : ℚ)
    (bits : RoutedPhysicalSearch.Addresses N j p Q r reserve) (W : Word)
    (returned : (RoutedPhysicalSearch.search N n A j p Q r xs fieldBad reserve bits).2=.row W) :
    ∀q : ℕ,q.Prime → 2^baseBits N<q → ¬(q:ℤ)∣fieldBad → ∀s : ZMod q,word W q s=0 := by
  unfold RoutedPhysicalSearch.search RoutedSourceTransaction.run RoutedSourceTransaction.search at returned
  obtain ⟨h,b,_,row⟩ := RoutedSourceSignedProduct.stepRow _ _ _ _ _ _ returned
  cases h
  exact trial (N:=N) (n:=n) j p Q r (fieldForm A Q r) xs fieldBad b W row
end RoutedPhysicalReturnedParity
#print axioms RoutedPhysicalReturnedParity.trial

#print axioms RoutedPhysicalReturnedParity.physical
