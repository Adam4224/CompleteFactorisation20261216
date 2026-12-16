module

public import LateMainSourceSearchCode
public import LateInternalReturnedWord
public import RoutedSourceSignedProduct
import all MainReturnedNormFactors
import all RoutedSourceSignedProduct

@[expose] public section

/-! Astra 6.2. The real source keeps its divided rational report and
its full norm report. Every reached child continues on the same field. -/
noncomputable section
namespace LateMainSourceReturned

open Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open FieldIncidences (Point)
open NativeLateMainSchedule (sourceWidth childCeiling)
open LateMainSourceSearch (RatCoins AlgCoins Address code run)
open LateSourceCommonQuota (domain)
open FifthPrintedGateWiring (accepts acceptsSmooth rawChecks rationalArgument algebraicArgument decodedInDomain)
open MainInternalChildLoop (Outcome Tape ordered orderedEntry)
open MainInternalRequestLoop (Atom Word)
open MainParentChildIncidences (tapeForm)
open MainInternalSignedRational (ValidRational)
open MainReturnedNormFactors (ValidNorm)
open FifthSourceIncidence (pointSlope)
open FifthRationalLedger (evalAtom evalCorrection rationalValue fieldValue)
open MainPrivateGenusLimit (Rough)
open FifthSignedSourceWord (sourceResidue)
open private coprimeRough internalResidue productOne from RoutedSourceSignedProduct
open private allReturned from MainReturnedNormFactors
open scoped Classical

set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

abbrev Block (k N : ℕ) (i : Fin 5) (p Q r : ℕ) (C : Type) :=
  RoutedSourceTransaction.RankBlock (domain k N i p Q r)
    (RatCoins N) (AlgCoins k N i) (Tape C (N.size+1))

def Semantics {d : ℕ} (N p Q r : ℕ) (F : FieldIncidences.Form d) (W : Word) : Prop :=
  (∀a∈W,ValidNorm F a ∧ IsUnit (evalAtom N Q r a) ∧
    ∀pe∈a.rational,pe.1.Prime ∧ pe.1≤y N ∧ 0<pe.2) ∧
  rationalValue N Q W*fieldValue N Q r W=(p:ZMod N)

theorem trial {k N n : ℕ} [NeZero N] (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (bits : Block k N i p Q r C) (W : Word)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (pp : p.Prime) (top : p≤2^topBits N) (rough : Rough N) (rle : y N≤2^topBits N)
    (pQ : p<Q) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (unit : IsUnit (Q:ZMod N)) (width : childCeiling k N i≤sourceWidth k N i/2)
    (known : ∀q (s : ZMod q) coins w,q.Prime → LatePrivateCutoffs.base k N<q →
      q≤childCeiling k N i → FieldIncidences.isRoot (tapeForm Q r f xs) q s.val →
      descend q s coins=.row w → ∀a∈w,LateInternalReturnedWord.Valid N Q r (tapeForm Q r f xs) a)
    (returned : (RoutedSourceTransaction.trial (code k N i n p Q r f xs fieldBad descend) () bits).outcome=.row W) :
    Semantics N p Q r (tapeForm Q r f xs) W := by
  let S := code k N i n p Q r f xs fieldBad descend
  let F := tapeForm Q r f xs
  obtain ⟨v,children,rank,raw,rat,alg,finish,word⟩ :=
    RoutedSourceSignedProduct.reached S () bits W returned
  let rr := S.rational () v bits.2.1
  let ar := S.algebraic () v bits.2.1 bits.2.2.1
  let a : Atom := ⟨p,v,rr.factors,ar.factors⟩
  let u := SmallPart.value a.rational
  have inside : v∈domain k N i p Q r := decodedInDomain rank
  have vR := LateMainSourceVerification.rationalVerifiedPoint pp hQ hr pQ inside raw rat
  have same : F=sampledForm Q r f xs := congrArg (sampledForm Q r f) done.symm
  have factors : accepts (childCeiling k N i) (FieldIncidences.norm F v) ar.factors := by
    rw [same]
    exact alg
  have denom : sourceWidth k N i/2<v.2 :=
    (mem_Ioc.mp (mem_product.mp (mem_filter.mp inside).1).2).1
  obtain ⟨_,_,_,_,_,z,_,eq⟩ :=
    @FifthOwnRationalPopulation.physical (y N) (M N) (sourceWidth k N i) p Q r pp.pos hQ hr v vR
  have uz : u=z := by
    change SmallPart.value rr.factors=z
    rw [rat.2.2]
    unfold rationalArgument
    rw [←eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pp.pos]
  have sm : SmoothIntervals.smooth (y N) u := by
    change SmoothIntervals.smooth (y N) (SmallPart.value rr.factors)
    rw [rat.2.2]
    exact acceptsSmooth rat
  have pU := (ZMod.isUnit_iff_coprime p N).mpr (pp.coprime_iff_not_dvd.mpr (rough p pp top))
  have head := sourceResidue v (show Q*v.1+p*u=r*v.2 by rw [uz];exact eq) unit
    ((ZMod.isUnit_iff_coprime u N).mpr (coprimeRough sm rle rough)) pU
  let go := fun (_ : Unit) q (coins : C)=>((),descend q (pointSlope q v) coins)
  let qs := ordered (LatePrivateCutoffs.base k N) fieldBad ar.factors
  have ended : (MainInternalChildLoop.run go (N.size+1) qs bits.2.2.2 ()).2=.row children := finish
  have tr := MainReturnedWord.childRows go (N.size+1) qs bits.2.2.2 () children ended
  have tail (atom : Atom) (mem : atom∈children.flatten) : LateInternalReturnedWord.Valid N Q r F atom := by
    obtain ⟨w,wm,am⟩:=List.mem_flatten.mp mem
    obtain ⟨q,hq,state,coins,h⟩:=allReturned go tr w wm
    obtain ⟨above,_,j,entry⟩:=orderedEntry hq
    obtain ⟨qp,cap,pos⟩:=factors.2.1 (q,j) entry
    have dv := factors.2.2 ▸ MainTopChildWitness.entryDivides entry pos
    letI : Fact q.Prime := ⟨qp⟩
    have cop := (primeCoprime qp raw.1 (cap.trans_lt (width.trans_lt denom))).symm
    have root : FieldIncidences.isRoot F q (pointSlope q v).val := (FieldIncidences.rootAtSlope F v cop).mp dv
    exact known q (pointSlope q v) coins w qp above cap root h atom am
  have every (atom : Atom) (hm : atom∈children.flatten) :=
    internalResidue atom (tail atom hm).1 rle rough unit
  have Wsplit : W=a::children.flatten := word
  refine ⟨?_,?_⟩
  · intro e he
    rw [Wsplit] at he
    rcases List.mem_cons.mp he with hs|rest
    · subst e
      exact ⟨⟨raw.2,raw.1.pos,childCeiling k N i,factors⟩,head.1,rat.2.1⟩
    · exact ⟨(tail e rest).2,(every e rest).1,(tail e rest).1.2.1⟩
  · calc
      _=(W.map (fun atom=>evalCorrection N Q atom*evalAtom N Q r atom)).prod := by
        rw [List.prod_map_mul]
        rfl
      _=_ := by
        have one := productOne (fun atom=>evalCorrection N Q atom*evalAtom N Q r atom)
          children.flatten (fun e he=>(every e he).2)
        rw [Wsplit,List.map_cons,List.prod_cons,one,mul_one]
        exact head.2

theorem actual {k N n : ℕ} [NeZero N] (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (bits : Address k N i p Q r C) (W : Word)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (pp : p.Prime) (top : p≤2^topBits N) (rough : Rough N) (rle : y N≤2^topBits N)
    (pQ : p<Q) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (unit : IsUnit (Q:ZMod N)) (width : childCeiling k N i≤sourceWidth k N i/2)
    (known : ∀q (s : ZMod q) coins w,q.Prime → LatePrivateCutoffs.base k N<q →
      q≤childCeiling k N i → FieldIncidences.isRoot (tapeForm Q r f xs) q s.val →
      descend q s coins=.row w → ∀a∈w,LateInternalReturnedWord.Valid N Q r (tapeForm Q r f xs) a)
    (returned : run k N i n p Q r f xs fieldBad descend bits=.row W) :
    Semantics N p Q r (tapeForm Q r f xs) W := by
  unfold run RoutedSourceTransaction.run RoutedSourceTransaction.search at returned
  obtain ⟨h,b,_,row⟩:=RoutedSourceSignedProduct.stepRow _ _ _ _ _ _ returned
  cases h
  exact trial i p Q r f xs fieldBad descend b W done pp top rough rle pQ hQ hr unit width known row

end LateMainSourceReturned
set_option linter.hashCommand false in
#print axioms LateMainSourceReturned.actual
