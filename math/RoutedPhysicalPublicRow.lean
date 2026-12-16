module

public import RoutedPhysicalReturnedParity
public import FifthSourcePublicRow

@[expose] public section

/-! Astra 6.2. The actual routed source and its executed descendants have
the checked norm reports and cancel all good above-base slope columns. -/
noncomputable section
namespace RoutedPhysicalPublicRow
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
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (width : childCeiling N j≤sourceWidth N j/2)
    (lo : baseBits N≤start N j) (hi : start N j≤firstBits N)
    (hgap : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → 2^step N e≤ internalWidth N e/2)
    (bounds : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → baseBits N≤step N e ∧ step N e≤e)
    (returned : (RoutedSourceTransaction.trial (code N n p Q r j f xs fieldBad) () bits).outcome=.row W) :
    (∀ a∈W,ValidNorm (tapeForm Q r f xs) a) ∧
    (∀q : ℕ,q.Prime → 2^baseBits N<q → ¬(q:ℤ)∣fieldBad → ∀s : ZMod q,word W q s=0) := by
  let S := code N n p Q r j f xs fieldBad
  obtain ⟨v,words,rank,checks,_rat,algGood,complete,shape⟩ :=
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
  constructor
  · have same : F=sampledForm Q r f xs := congrArg (sampledForm Q r f) done.symm
    have exactFactors : accepts (childCeiling N j) (FieldIncidences.norm F v) fs := by
      rw [same]
      exact algGood
    have inside : v∈MainRoutedRaw.domain N j p Q r := decodedInDomain rank
    have large : sourceWidth N j/2<v.2 := (mem_Ioc.mp (mem_product.mp (mem_filter.mp inside).1).2).1
    have child : List.Forall₂ (fun _ w=>∀ a∈w,ValidNorm F a) qs words := by
      refine foreachChild tr ?_
      intro q qmem w proof a hp
      obtain ⟨k,tape,h⟩ := proof
      obtain ⟨_,_,e,entry⟩ := orderedEntry qmem
      obtain ⟨qp,qcap,ep⟩ := exactFactors.2.1 (q,e) entry
      have dv := exactFactors.2.2 ▸ MainTopChildWitness.entryDivides entry ep
      letI : Fact q.Prime := ⟨qp⟩
      have cop : v.2.Coprime q := (primeCoprime qp checks.1 (qcap.trans_lt (width.trans_lt large))).symm
      have root : FieldIncidences.isRoot F q (pointSlope q v).val := (FieldIncidences.rootAtSlope F v cop).mp dv
      dsimp only [down,RoutedExecutedDescendants.dispatch] at h
      split at h
      · rename_i ok
        let key := MainInternalRecursiveEntry.key N q ok.1 ok.2 (pointSlope q v)
        have slopeEq : MainInternalRecursiveExecution.slope key=pointSlope q v := ZMod.natCast_zmod_val _
        have root' : FieldIncidences.isRoot F key.1.val (MainInternalRecursiveExecution.slope key).val := by
          rw [slopeEq]
          exact root
        have verified : ∀ a∈w,ValidNorm F a :=
          internalNorm (N:=N) (n:=n) (Q:=Q) (r:=r) (F:=F) (H:=Unit)
            (GR:=MainExecutedGateJoin.RatCoins N) (GA:=MainExecutedAlgebraicGate.Coins N)
            hgap bounds R fieldBad N.size.size (start N j) key tape k w lo hi qp root' h
        exact verified a hp
      · cases h
    intro a ha
    rw [shape] at ha
    rcases List.mem_cons.mp ha with h | rest
    · subst a
      exact ⟨checks.2,checks.1.pos,childCeiling N j,exactFactors⟩
    · clear tr ret complete shape
      clear ha
      generalize qs = ql at child
      induction child with
      | nil => simp at rest
      | @cons _q w _qt ws every _ ih =>
        rcases List.mem_append.mp (by simpa only [List.flatten_cons] using rest) with hd | tl
        · exact every a hd
        · exact ih tl
  · exact RoutedPhysicalReturnedParity.trial j p Q r f xs fieldBad bits W returned

theorem physical {N n : ℕ} (A : OriginalMainLocalCount.BaseFamily N n)
    (j : Fin 5) (p Q r : ℕ) (xs : List (Option ℤ)) (fieldBad : ℤ) (reserve : ℚ)
    (bits : RoutedPhysicalSearch.Addresses N j p Q r reserve) (W : Word)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (width : childCeiling N j≤sourceWidth N j/2)
    (lo : baseBits N≤start N j) (hi : start N j≤firstBits N)
    (hgap : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → 2^step N e≤ internalWidth N e/2)
    (bounds : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → baseBits N≤step N e ∧ step N e≤e)
    (returned : (RoutedPhysicalSearch.search N n A j p Q r xs fieldBad reserve bits).2=.row W)
    (leadDiv : tapeForm Q r (fieldForm A Q r) xs (Fin.last (n+2))∣fieldBad) :
    let F:=tapeForm Q r (fieldForm A Q r) xs
    (∀ a∈W,ValidNorm F a) ∧
    ∀q : ℕ,q.Prime → 2^baseBits N<q → ¬(q:ℤ)∣fieldBad →
      (∀s : ZMod q,publicColumn F W q s=0) ∧
      (W.map (fun a=>((FieldIncidences.norm F a.point).factorization q:ZMod 2))).sum=0 := by
  unfold RoutedPhysicalSearch.search RoutedSourceTransaction.run RoutedSourceTransaction.search at returned
  obtain ⟨h,b,_,row⟩ := RoutedSourceSignedProduct.stepRow _ _ _ _ _ _ returned
  cases h
  let F:=tapeForm Q r (fieldForm A Q r) xs
  have certified := trial (N:=N) (n:=n) j p Q r (fieldForm A Q r) xs fieldBad b W done width lo hi hgap bounds row
  refine ⟨certified.1,?_⟩
  intro q prime above good
  exact columnsOfReturned F W fieldBad prime good leadDiv certified.1
    (fun s=>(numericalColumn_eq F W q s certified.1).trans (certified.2 q prime above good s))

/-- On every eventually valid printed source tag the four geometric guards
come from the routed schedule, independently of numerical gate success. -/
theorem onTag : ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ)
    (A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ)
    (xs : List (Option ℤ)) (fieldBad : ℤ) (reserve : ℚ)
    (bits : RoutedPhysicalSearch.Addresses N j p Q r reserve) (W : Word),
    Tagged N j p →
    xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) →
    (RoutedPhysicalSearch.search N n A j p Q r xs fieldBad reserve bits).2=.row W →
    let F:=tapeForm Q r (fieldForm A Q r) xs
    F (Fin.last (n+2))∣fieldBad →
    (∀ a∈W,ValidNorm F a) ∧
    ∀q : ℕ,q.Prime → 2^baseBits N<q → ¬(q:ℤ)∣fieldBad →
      (∀s : ZMod q,publicColumn F W q s=0) ∧
      (W.map (fun a=>((FieldIncidences.norm F a.point).factorization q:ZMod 2))).sum=0 := by
  filter_upwards [MainRoutedRational.actualGuards,RoutedExecutedChildren.levels,
    MainInternalChildren.denominatorGap,OriginalMainRootedResidual.printedStep] with N geom levels gap shrink
  intro n A j p Q r xs bad reserve bits W tag done returned F lead
  obtain ⟨_,s,band,_⟩ := tag
  obtain ⟨lo,hi,_⟩ := levels j
  have bounds e a b : baseBits N≤step N e ∧ step N e≤e :=
    ⟨le_max_left _ _,(shrink e a b).2.2.1⟩
  exact physical A j p Q r xs bad reserve bits W done (geom j s band).childUnderWidth
    lo hi gap bounds returned lead
end RoutedPhysicalPublicRow
