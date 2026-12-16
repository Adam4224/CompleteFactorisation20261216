module

public import LateMainSourceSearchCode
public import LateMainSourceRankPrice
import all MainRoutedRaw

@[expose] public section

/-! Astra 6.2. A real capped late main source transaction. The raw
rank, reports, certified arguments and immediate child marks all
come from the same original field word. -/
noncomputable section
namespace LateMainSourceSearch
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open FifthIncomingPublic (BaseFamily marked)
open MainPrivateGenusLimit (Rough)
open MainRoutedSchedule (Tagged)
open MainRoutedRational (lowEdge)
open NativeLateMainSchedule (childCeiling baseBits levelBits)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (ordinary)
open FieldIncidences (Point)
open FifthPrintedGateWiring (TreeResult Report accepts misses incompleteTrees missesFromTrees rationalArgument algebraicArgument)
open MainRoutedSchedule (Bands)
open LateMainSourceFirstStep (Child children)
open LateSourceCommonQuota (domain)
open LateMainSourceCleanPoint (Bad clean fails)
open LateMainSourceNorm (Supported)
open FifthSourceIncidence (pointSlope)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word)
open FifthPrintedStoppedSource (algebraicInverse rawInverse)
open MainInternalDepthFirst (budgetScale)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open scoped Topology Classical BigOperators
open private pointsSubset from MainRoutedRaw
set_option maxHeartbeats 9800000
set_option maxRecDepth 25000

theorem completed {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(i : Fin 5) (p n : ℕ),Tagged N i p → n+2=mainDegree N →
    ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (Q r : ℕ),
    Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀(xs : List (Option ℤ)),xs.length=n+2 → Supported k N xs →
    ∀ (tree : Bad (fun q : Child k N i=>q.val)) (retained : Bool),
    let f:=base.form Q r
    ¬fails (fun q : Child k N i=>q.val) tree retained k i p Q r large f xs →
    ∀ (fieldBad : ℤ) {C : Type} [Fintype C] (descend : ∀q : ℕ,ZMod q→C→Outcome N Word),
      (∀(q : Child k N i) (t : ZMod q.val),marked Q r f t xs → NumericalPrimeBands.bad q.val → tree q Q r t xs) →
      NextPrice tree Q r f xs descend →
      budgetScale N*((univ : Finset (Address k N i p Q r C)).filter
        (fun bits=>(run k N i n p Q r f xs fieldBad descend bits).failedFlag=true)).card≤
      Fintype.card (Address k N i p Q r C) := by
  filter_upwards [LateSourceCommonQuota.actual indexed rh grh,LateMainSourceNorm.arguments indexed,
    NativeLateMainSchedule.actualGuards indexed,
    MainExecutedRationalGate.cutoffTop.eventually (MainExecutedRationalGate.allReports rh (publishedFibres lpp)),
    algebraicPrice indexed rh lpp cp models,LateMainSourceChildAddress.all indexed,LateMainSourceChildAddress.site indexed,
    (baseTop indexed).eventually_ge_atTop 8,eventually_gt_atTop (0:ℕ)]
    with N prices arguments guards rational algebraic child site big pos
  intro nz odd rough i p n tag deg G irr mon bd base large Q r hQ hr xs len sup tree retained f good
    fieldBad C Cfinite descend stored next
  let S:=code k N i n p Q r f xs fieldBad descend
  let D:=domain k N i p Q r
  let R:=rationalPoints k N i p Q r
  let Z:=ordinary k N i p Q r f xs
  let K:=clean (fun q : Child k N i=>q.val) tree k N n i p Q r f xs
  let Y:=childCeiling k N i
  have P := prices odd rough i p n tag deg irr mon bd base large Q r hQ hr (fun q : Child k N i=>q.val) tree xs retained good
  have own : ¬LateMainSourceCleanPoint.ownBad retained k i p Q r large f xs := fun e=>good (Or.inl e)
  have unit : IsUnit (Q:ZMod N) := Classical.not_not.mp (fun e=>own (Or.inl (Or.inl e)))
  have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra h
    have hb : ¬NativeLateMainOwnRealizedTail.failure retained k i p Q r large f xs := fun e=>own (Or.inr e)
    let μ:=LateMainSourceCleanPoint.localMean retained k i p Q r large f
    have badEq : NativeLateMainOwnRealizedTail.failure retained k i p Q r large f xs ↔
        μ=0 ∨ (1/2:ℝ)*μ < |μ| := by
      unfold NativeLateMainOwnRealizedTail.failure FiniteRealizedTail.failure
      simp only [NativeLateMainFixedCount.observed,if_pos unit,NativeLateMainFixedCount.potential,ordinary,
        if_neg h,card_empty,Nat.cast_zero,zero_sub,abs_neg]; rfl
    rw [badEq,not_or] at hb
    have b := le_of_not_gt hb.2
    have a := abs_nonneg μ
    have c := le_abs_self μ
    exact hb.1 (by linarith only [a,b,c])
  obtain ⟨pp,s,band,hp⟩:=tag
  have hp' := MainRoutedOwnNative.tagMembership pp hp
  have pQ : p<Q := ((sourcePrimeData hp').2.2.trans (guards i s band).upperTag).trans_lt (fieldPrimeData hQ).2.1
  have anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ) := (base.valid Q hQ r hr).2.2.2.1
  have kZ : K⊆Z := sdiff_subset
  have zR : Z⊆R := by
    intro v hv
    change v∈ordinary k N i p Q r f xs at hv
    simp only [ordinary,if_pos done,mem_filter] at hv
    exact hv.1
  have rD : R⊆D := by
    change FifthOwnRationalPopulation.points (y N) (M N) (NativeLateMainSchedule.sourceWidth k N i) p Q r⊆
      FifthChildRationalPopulation.rawBox p (M N) (NativeLateMainSchedule.sourceWidth k N i) Q r ((r:ZMod p)*(Q:ZMod p)⁻¹)
    exact @pointsSubset (y N) (M N) (NativeLateMainSchedule.sourceWidth k N i) p Q r pp hQ hr pQ
  have toR : K⊆R := kZ.trans zR
  have toD : K⊆D := toR.trans rD
  have size (v : Point) (hv : v∈K) :
      rationalArgument p Q r v≤N^3 ∧ algebraicArgument n Q r f xs v≤N^3 :=
    arguments deg base Q hQ r hr xs sup i p v (toD hv)
  have qHit (v : Point) (hv : v∈K) (q : ℕ) (qp : q.Prime)
      (above : LatePrivateCutoffs.base k N<q) (cap : q≤Y)
      (dvd : q∣algebraicArgument n Q r f xs v) :
      ¬NumericalPrimeBands.bad q ∧
        budgetScale N*((univ : Finset C).filter (fun t=>(descend q (pointSlope q v) t).failedFlag=true)).card≤Fintype.card C := by
    let addr : Child k N i := ⟨q,(child i q).mpr ⟨qp,above,cap⟩⟩
    have props := site i s band rough Q r hQ hr n p hp' f anchor xs len tree v hv addr dvd
    exact ⟨fun miss=>props.2 (stored addr (pointSlope q v) props.1 miss),next addr (pointSlope q v) props.1 props.2⟩
  have gates : RoutedSourceTransaction.GateBounds S R Z K :=
    LateMainSourceRankPrice.gates f xs fieldBad descend K pp pQ hQ hr done pos big kZ toR size
      (fun a ap fit=>rational N a pos ap fit) (algebraic i) qHit
  exact RoutedSourceTransaction.abortCard S gates rD zR kZ
    (algebraicInverse (LatePrivateCutoffs.zetaQ k) N) (rawTapeInverse k N)
    (Nat.pow_pos (by decide)) (by rw [rawTapeInverse_eq]; exact Nat.pow_pos (by decide))
    P.1 (P.2.1.trans (Nat.mul_le_mul_right _ (by decide : 2≤16)))
    (by rw [rawTapeInverse_eq]; exact P.2.2) ()

end LateMainSourceSearch
set_option linter.hashCommand false in
#print axioms LateMainSourceSearch.completed
