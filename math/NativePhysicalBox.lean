module

public import NativeReturnedBox
public import RoutedPhysicalPublicRow
public import RoutedPrivateFactorSearch
public import PrivateWordProduct

@[expose] public section

/-! Astra 6.2. Width certificate for every numerical atom actually returned
from the five physical source windows and their private factor list. -/
noncomputable section
namespace NativePhysicalBox

open NativeReturnedBox MainRoutedSchedule MainInternalChildLoop
open MainInternalRequestLoop
open FifthOwnRationalPopulation (rationalCutoff)
open OriginalMainLocalCount (fieldForm)
open MainParentChildIncidences (tapeForm)
open FifthPrintedGateWiring (rationalArgument algebraicArgument decodedInDomain)
open FifthSourceIncidence (pointSlope)
open FifthWindowCase (baseBits firstBits)
open RoutedExecutedChildren (start)
open scoped Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

theorem source {N n : ℕ} (B : OriginalMainLocalCount.BaseFamily N n)
    (j : Fin 5) (p Q r : ℕ) (xs : List (Option ℤ)) (bad : ℤ) (reserve : ℚ)
    (bits : RoutedPhysicalSearch.Addresses N j p Q r reserve) (W : Word)
    (ret : (RoutedPhysicalSearch.search N n B j p Q r xs bad reserve bits).2 = .row W) :
    Within (windowWidth N j) W := by
  unfold RoutedPhysicalSearch.search RoutedSourceTransaction.run RoutedSourceTransaction.search at ret
  obtain ⟨h,b,_,row⟩ := RoutedSourceSignedProduct.stepRow _ _ _ _ _ _ ret
  cases h
  let f := fieldForm B Q r
  let S := RoutedNumericalReports.code N n p Q r j f xs bad
  obtain ⟨v,words,rank,_,_,_,finished,shape⟩ :=
    RoutedSourceSignedProduct.reached (N:=N) (p:=p) (y:=rationalCutoff N) (Y:=childCeiling N j)
      (D:=MainRoutedRaw.domain N j p Q r) (a:=rationalArgument p Q r)
      (b:=algebraicArgument n Q r f xs) S () b W row
  have front : Box (sourceWidth N j) v := raw_box (decodedInDomain rank)
  let R := FifthExecutedRecognition.internal N n Q r (tapeForm Q r f xs)
  let fs := (S.algebraic () v b.2.1 b.2.2.1).factors
  let down := fun z q => RoutedExecutedDescendants.dispatch j R bad z q (pointSlope q v)
  let V := treeWidth N N.size.size (start N j)
  have child : Within V words.flatten := by
    refine child_bound V down ?_ (childCeiling N j) (ordered (2^baseBits N) bad fs) b.2.2.2 () words ?_
    · intro z q t w out
      dsimp only [down, RoutedExecutedDescendants.dispatch] at out
      split at out
      · exact internal R bad _ _ _ _ _ _ out
      · cases out
    · exact finished
  intro a ha
  rw [shape] at ha
  rcases List.mem_cons.mp ha with hd|tl
  · subst a
    exact ⟨front.1.trans (le_max_left _ _), front.2.trans (le_max_left _ _)⟩
  · exact within_mono (le_max_right _ _) child a tl

private theorem allRecords {N : ℕ} (T : ℕ → Type) (find : (p : ℕ) → T p → Outcome N Word)
    (V : ℕ) (bound : ∀ p t W, find p t = .row W → Within V W)
    (fs : SmallPart.Factors) (bits : PrivateFactorSearchLoop.Coins T fs) (ws : PrivateWordProduct.Records)
    (ret : PrivateFactorSearchLoop.run T find fs bits = .row ws) : ∀ w ∈ ws, Within V w.2 := by
  induction fs generalizing ws with
  | nil => cases ret; simp
  | cons pe ps ih =>
    obtain ⟨head,tail⟩ := bits
    cases one : find pe.1 head with
    | failed => simp [PrivateFactorSearchLoop.run, one] at ret
    | factor d ok => simp [PrivateFactorSearchLoop.run, one] at ret
    | row w =>
      cases more : PrivateFactorSearchLoop.run T find ps tail with
      | failed => simp [PrivateFactorSearchLoop.run, one, more, PrivateFactorSearchLoop.consReturned] at ret
      | factor d ok => simp [PrivateFactorSearchLoop.run, one, more, PrivateFactorSearchLoop.consReturned] at ret
      | row tailRows =>
        simp only [PrivateFactorSearchLoop.run, one, more, PrivateFactorSearchLoop.consReturned, Outcome.row.injEq] at ret
        subst ws
        intro x hx
        rcases List.mem_cons.mp hx with first|remaining
        · subst x
          exact bound pe.1 head w one
        · exact ih tail tailRows more x remaining

theorem private_records {N n : ℕ} (B : OriginalMainLocalCount.BaseFamily N n) (Q r : ℕ)
    (xs : List (Option ℤ)) (bad : ℤ) (reserve : ℚ) (fs : SmallPart.Factors)
    (bits : RoutedPrivateFactorSearch.RowTape N Q r reserve fs) (ws : PrivateWordProduct.Records)
    (ret : RoutedPrivateFactorSearch.run N n B Q r xs bad reserve fs bits = .row ws) :
    ∀ w ∈ ws, Within (mainWidth N) w.2 := by
  unfold RoutedPrivateFactorSearch.run at ret
  refine allRecords _ _ _ ?_ fs bits ws ret
  intro p tape W found
  exact within_mono (window_le N (PrivateFactorSearchLoop.slot N p))
    (source B (PrivateFactorSearchLoop.slot N p) p Q r xs bad reserve tape W found)

end NativePhysicalBox
