module

public import LateMainSourceSearchCode
public import RoutedSourceTransactionBounds

@[expose] public section

/-! Astra 6.2. At each actual late source point, the numerical gate
and its child loop consume the checked reports for that same rank. -/
noncomputable section
namespace LateMainSourceRankPrice
open Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (childCeiling)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (ordinary)
open FieldIncidences (Point)
open FifthPrintedGateWiring (accepts incompleteTrees missesFromTrees rationalArgument algebraicArgument)
open MainInternalChildLoop (Outcome Tape ordered orderedEntry)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open LateMainSourceSearch (RatCoins AlgCoins algReport code)
open LateSourceCommonQuota (domain)
open FifthSourceIncidence (pointSlope)
open scoped Classical
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

theorem gates {k N n p Q r : ℕ} {i : Fin 5} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) {C : Type} [Fintype C]
    (descend : ∀q : ℕ,ZMod q→C→Outcome N Word) (K : Finset Point)
    (pp : p.Prime) (pQ : p<Q) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (np : 0<N) (large : 8≤LatePrivateCutoffs.base k N)
    (kZ : K⊆ordinary k N i p Q r f xs) (kR : K⊆rationalPoints k N i p Q r)
    (height : ∀v∈K,rationalArgument p Q r v≤N^3 ∧ algebraicArgument n Q r f xs v≤N^3)
    (rat : ∀a : ℕ,0<a → a≤N^3 →
      16*(incompleteTrees N (y N) (MainExecutedRationalGate.report N (y N) a)).card≤Fintype.card (RatCoins N))
    (alg : ∀a : ℕ,0<a → a≤N^3 →
      (∀q : ℕ,q.Prime → LatePrivateCutoffs.base k N<q → q∣a → q≤childCeiling k N i → ¬NumericalPrimeBands.bad q) →
      16*(incompleteTrees N (childCeiling k N i) (algReport k N i a)).card≤Fintype.card (AlgCoins k N i))
    (hit : ∀v∈K,∀q : ℕ,q.Prime → LatePrivateCutoffs.base k N<q → q≤childCeiling k N i →
      q∣algebraicArgument n Q r f xs v →
      ¬NumericalPrimeBands.bad q ∧
        budgetScale N*((univ : Finset C).filter (fun t=>(descend q (pointSlope q v) t).failedFlag=true)).card≤Fintype.card C) :
    RoutedSourceTransaction.GateBounds (code k N i n p Q r f xs fieldBad descend)
      (rationalPoints k N i p Q r) (ordinary k N i p Q r f xs) K := by
  let S:=code k N i n p Q r f xs fieldBad descend
  let Y:=childCeiling k N i
  have clean (v : Point) (hv : v∈K) :=
    LateMainSourceVerification.rationalCleanPoint pp hQ hr (kR hv)
  constructor
  · exact fun v hv raw fs ok=>LateMainSourceVerification.rationalVerifiedPoint pp hQ hr pQ hv raw ok
  · exact fun v hv fs ok=>LateMainSourceVerification.algebraicVerifiedPoint f done hv ok
  · exact fun v hv=>(clean v hv).1
  · intro _ v hv
    have sm := (clean v hv).2
    let a:=rationalArgument p Q r v
    let T:=MainExecutedRationalGate.report N (y N) a
    exact (Nat.mul_le_mul_left 16 (missesFromTrees N (y N) T sm)).trans
      (rat a (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) (height v hv).1)
  · intro _ v _ hv _ _
    have sm := LateMainSourceVerification.algebraicCleanPoint f (kZ hv)
    let a:=algebraicArgument n Q r f xs v
    exact (Nat.mul_le_mul_left 16 (missesFromTrees N Y (algReport k N i a) sm)).trans
      (alg a (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm))
        (height v hv).2 (fun q qp b dvd c=>(hit v hv q qp b c dvd).1))
  · intro h v rBits aBits hv verified
    let fs := (S.algebraic h v rBits aBits).factors
    let qs := ordered (LatePrivateCutoffs.base k N) fieldBad fs
    let child := fun (_ : Unit) q (bits : C)=>((),descend q (pointSlope q v) bits)
    have cap : qs.length≤N.size+1 := AuxiliaryExecutedGatePrice.orderedSmall large verified (height v hv).2
    have tail (q : ℕ) (hq : q∈qs) (z : Unit) :
        budgetScale N*((univ : Finset C).filter (fun t=>(child z q t).2.failedFlag=true)).card≤Fintype.card C := by
      obtain ⟨above,_,a,entry⟩:=orderedEntry hq
      obtain ⟨qp,qY,pow⟩:=verified.2.1 (q,a) entry
      have qd : q∣algebraicArgument n Q r f xs v :=
        verified.2.2 ▸ MainTopChildWitness.entryDivides entry pow
      exact (hit v hv q qp above qY qd).2
    let bad := ((univ : Finset (Tape C (N.size+1))).filter
      (fun ts=>(MainInternalChildLoop.run child (N.size+1) qs ts ()).2.failedFlag=true)).card
    change 16*bad≤Fintype.card (Tape C (N.size+1))
    exact (Nat.mul_le_mul_right bad (by decide : 16≤32)).trans (AuxiliaryExecutedGatePrice.childLoop32 child qs cap np tail)

end LateMainSourceRankPrice
set_option linter.hashCommand false in
#print axioms LateMainSourceRankPrice.gates
