module

public import RetainedEmittedPrice
public import Mathlib.Data.Nat.Size
public import PrivatePhysicalColumns
public import NativePhysicalBox
public import AuxiliaryReturnedFactors
public import Batteries.Tactic.OpenPrivate
import all PrivatePhysicalColumns
import all RoutedSourceSignedProduct

@[expose] public section

/-! Astra 6.2. Actual accepted rational lists in retained and pivot
words have their positive, exact integer cofactors. This provenance
does not follow from the public matrix's parity predicates. -/
noncomputable section
namespace RetainedRationalProvenance
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainRoutedSchedule
open OriginalMainLocalCount (fieldForm)
open MainInternalRequestLoop (Word Atom)
open MainParentChildIncidences (tapeForm)
open PrivateWordProduct (Records)
open PrivateFactorSearchLoop (slot)
open FifthPrintedGateWiring (rationalArgument algebraicArgument accepts)
open private childRational from RoutedSourceSignedProduct
open private listWitness from PrivatePhysicalColumns
open scoped Classical BigOperators
set_option maxHeartbeats 6500000
set_option maxRecDepth 17500

def Verified (y r : ℕ) (a : Atom) : Prop :=
  ∃ c≤r*a.point.2, accepts y c a.rational

theorem main_source {N n : ℕ} (A : OriginalMainLocalCount.BaseFamily N n)
    (j : Fin 5) (p Q r : ℕ) (xs : List (Option ℤ)) (bad : ℤ) (reserve : ℚ)
    (bits : RoutedPhysicalSearch.Addresses N j p Q r reserve) (W : Word)
    (ret : (RoutedPhysicalSearch.search N n A j p Q r xs bad reserve bits).2=.row W) :
    ∀ a∈W,Verified (rationalCutoff N) r a := by
  unfold RoutedPhysicalSearch.search RoutedSourceTransaction.run RoutedSourceTransaction.search at ret
  obtain ⟨h,b,_,row⟩ := RoutedSourceSignedProduct.stepRow _ _ _ _ _ _ ret
  cases h
  let f := fieldForm A Q r
  let S := RoutedNumericalReports.code N n p Q r j f xs bad
  obtain ⟨v,words,_rank,_checks,rat,_alg,finished,shape⟩ :=
    RoutedSourceSignedProduct.reached (N:=N) (p:=p) (y:=rationalCutoff N) (Y:=childCeiling N j)
      (D:=MainRoutedRaw.domain N j p Q r) (a:=rationalArgument p Q r)
      (b:=algebraicArgument n Q r f xs) S () b W row
  let R := FifthExecutedRecognition.internal N n Q r (tapeForm Q r f xs)
  have tail := childRational j R bad v (S.algebraic () v b.2.1 b.2.2.1).factors () b.2.2.2 words finished
  intro a ha
  rw [shape] at ha
  rcases List.mem_cons.mp ha with front|back
  · subst a
    exact ⟨_,(Nat.div_le_self _ _).trans (Nat.sub_le ..),rat⟩
  · exact ⟨_,Nat.sub_le ..,tail a back⟩

theorem main_record {N n : ℕ} (A : OriginalMainLocalCount.BaseFamily N n)
    (Q r : ℕ) (xs : List (Option ℤ)) (bad : ℤ) (reserve : ℚ) (fs : SmallPart.Factors)
    (coins : RoutedPrivateFactorSearch.RowTape N Q r reserve fs) (ws : Records)
    (ret : RoutedPrivateFactorSearch.run N n A Q r xs bad reserve fs coins=.row ws) :
    ∀ w∈ws,∀ a∈w.2,Verified (rationalCutoff N) r a := by
  let T := RoutedPrivateFactorSearch.TagTape N Q r reserve
  let find := fun p (u : T p)=>(RoutedPhysicalSearch.search N n A (slot N p) p Q r xs bad reserve u).2
  have witnesses := listWitness T find fs coins ws ret
  intro w hw
  obtain ⟨_,t,returned⟩ := witnesses w.1 w.2 hw
  exact main_source A (slot N w.1.1) w.1.1 Q r xs bad reserve t w.2 returned

theorem auxiliary_source {N n Q r p : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (bits : AuxiliaryExecutedTree.SourceTape N Q r p) (W : Word)
    (ret : AuxiliaryExecutedTree.source N Q r p F bad bits=.row W) :
    ∀ a∈W,Verified (AuxiliaryPrintedProfile.parentCap AuxiliaryPrintedFieldSupply.first N) r a := by
  intro a ha
  have certified := ((AuxiliaryReturnedFactors.sourceValid F bad bits W ret).1 a ha).2
  exact ⟨_,Nat.sub_le ..,certified⟩

theorem rational_length {y r : ℕ} {a : Atom} (h : Verified y r a) :
    a.rational.length<(r*a.point.2).size := by
  obtain ⟨c,height,cert⟩ := h
  have checked : SmallPart.verified y a.rational := by
    intro pe hp
    obtain ⟨prime,cap,pos⟩ := cert.2.1 pe hp
    exact ⟨⟨prime.two_le,fun _ _=>prime.dvd_mul.mp⟩,cap,pos⟩
  have bound := RetainedEmittedPrice.factor_length y a.rational checked
  rw [cert.2.2] at bound
  exact bound.trans_le (Nat.size_le_size height)

end RetainedRationalProvenance
#print axioms RetainedRationalProvenance.main_record
#print axioms RetainedRationalProvenance.auxiliary_source
#print axioms RetainedRationalProvenance.rational_length
