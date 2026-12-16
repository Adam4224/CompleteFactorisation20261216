module

public import LateMainSourceReturned
import all MainReturnedNormFactors

@[expose] public section

/-! Astra 6.2. Every returned source head has coordinates in the
literal raw crop. The tails use the same bound from the child driver. -/
noncomputable section
namespace LateMainSourceReturnedPoints
open Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FieldIncidences (Point)
open NativeLateMainSchedule (sourceWidth childCeiling)
open LateMainSourceSearch (Address code run)
open LateMainSourceReturned (Block)
open LateSourceCommonQuota (domain)
open FifthPrintedGateWiring (decodedInDomain)
open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word)
open FifthSourceIncidence (pointSlope)
open private allReturned from MainReturnedNormFactors
open scoped Classical
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

theorem localPrice {k N n : ℕ} (i : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (B : ℕ) (width : sourceWidth k N i≤B)
    (known : ∀q s bits w,descend q s bits=.row w→∀atom∈w,atom.point.1≤B ∧ atom.point.2≤B)
    (bits : Block k N i p Q r C) (W : Word)
    (returned : (RoutedSourceTransaction.trial (code k N i n p Q r f xs fieldBad descend) () bits).outcome=.row W) :
    ∀atom∈W,atom.point.1≤B ∧ atom.point.2≤B := by
  let S:=code k N i n p Q r f xs fieldBad descend
  obtain ⟨v,ws,rank,_,_,_,completed,shape⟩:=RoutedSourceSignedProduct.reached S () bits W returned
  have inside : v∈domain k N i p Q r := decodedInDomain rank
  obtain ⟨a,b⟩:=mem_product.mp (mem_filter.mp inside).1
  have bp : v.2≤sourceWidth k N i := ((mem_Ioc.mp b).2).trans (by omega)
  let fs:=(S.algebraic () v bits.2.1 bits.2.2.1).factors
  let qs:=ordered (LatePrivateCutoffs.base k N) fieldBad fs
  let go := fun (_ : Unit) (q : ℕ) (t : C)=>((),descend q (pointSlope q v) t)
  have row : (MainInternalChildLoop.run go (N.size+1) qs bits.2.2.2 ()).2=.row ws := completed
  have trace := MainReturnedWord.childRows go (N.size+1) qs bits.2.2.2 () ws row
  intro atom ha
  rw [shape] at ha
  rcases List.mem_cons.mp ha with eq|tail
  · subst atom
    exact ⟨(mem_range.mp a).le.trans width,bp.trans width⟩
  · obtain ⟨w,hw,wa⟩:=List.mem_flatten.mp tail
    obtain ⟨q,_,_,coins,hit⟩:=allReturned go trace w hw
    exact known q (pointSlope q v) coins w hit atom wa

theorem actual {k N n : ℕ} (i : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (B : ℕ) (width : sourceWidth k N i≤B)
    (known : ∀q s bits w,descend q s bits=.row w→∀atom∈w,atom.point.1≤B ∧ atom.point.2≤B)
    (bits : Address k N i p Q r C) (W : Word)
    (returned : run k N i n p Q r f xs fieldBad descend bits=.row W) :
    ∀atom∈W,atom.point.1≤B ∧ atom.point.2≤B := by
  unfold run RoutedSourceTransaction.run RoutedSourceTransaction.search at returned
  obtain ⟨h,b,_,row⟩:=RoutedSourceSignedProduct.stepRow _ _ _ _ _ _ returned
  cases h
  exact localPrice i p Q r f xs fieldBad descend B width known b W row

end LateMainSourceReturnedPoints
set_option linter.hashCommand false in
#print axioms LateMainSourceReturnedPoints.actual
