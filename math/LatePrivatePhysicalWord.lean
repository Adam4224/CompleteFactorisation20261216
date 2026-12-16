module

public import LatePrivatePhysicalSearchCode
public import LateMainSourceReturned
public import PrivateWordProduct
public import LateMainSourceCompleteWord

@[expose] public section

/-! Astra 6.2. For every returned late physical list, the displayed
private residue is exactly that retained reduced norm with multiplicity. -/
noncomputable section
namespace LatePrivatePhysicalWord
open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open FifthIncomingPublic (BaseFamily)
open MainPrivateGenusLimit (Rough)
open MainRoutedSchedule (Tagged route)
open MainRoutedRational (lowEdge)
open MainParentChildIncidences (tapeForm)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainPrivateScreenReports (State launchable)
open MainReturnedNormFactors (ValidNorm)
open LatePrivatePhysicalSearch (run descend Addresses Coins)
open LatePrivateSourceList (Block source)
open LateMainSourceFirstStep (Child address bound)
open LatePrivateSourceCoverage (mask)
open PrivateWindowMinimum (represented)
open NativeLateMainJointLaw (Tape law accepted)
open OriginalFieldLaw FiniteExpectation
open KalaiClassLaw (Reduced)
open NativeLateMainSchedule (childCeiling sourceWidth)
open LateInternalExecutedRecognition (internal)
open scoped Topology Classical
set_option maxRecDepth 28000
set_option maxHeartbeats 12500000

theorem actual {k : ℕ} (indexed : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Rough N →
    ∀(n : ℕ) {G : Polynomial (ZMod 2)},
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (env : 0<envSize (M N)) (z : Tape),
    z∈(law k N (M N) (n+2) large env).support → accepted (N:=N) base.form z →
    ∀(a : ℕ) (st : State a),launchable N st → ∀fieldBad : ℤ,
    ∀(bits : Addresses k N z.1.1 z.1.2 st.factors) (words : PrivateWordProduct.Records),
    let f:=base.form z.1.1 z.1.2
    run k N n z.1.1 z.1.2 f z.2 fieldBad st.factors bits=.row words →
    words.map Prod.fst=st.factors ∧ PrivateWordProduct.units N z.1.1 z.1.2 words ∧
    PrivateWordProduct.value N z.1.1 z.1.2 words=(a:ZMod N) ∧
    ∀pe∈words,∀atom∈pe.2,ValidNorm (tapeForm z.1.1 z.1.2 f z.2) atom ∧
      ∀entry∈atom.rational,entry.1.Prime ∧ entry.1≤y N ∧ 0<entry.2 := by
  filter_upwards [LateMainSourceChildAddress.all indexed,
    LateInternalReturnedWord.original indexed,NativeLateMainSchedule.actualGuards indexed,
    PhysicalLateMainAssembly.tagRange indexed] with N child internalWord guards top
  intro nz rough n G base large env z hz ac a st ready fieldBad bits words f done
  let Q:=z.1.1
  let r:=z.1.2
  let xs:=z.2
  let F:=tapeForm Q r f xs
  let ds:=descend k N n Q r f xs fieldBad
  have rz : z.1∈(PhysicalUnmarkedLaw.rational (M N) env).support := (mem_sigma.mp hz).1
  obtain ⟨hQ,hr⟩:=mem_product.mp rz
  have ok := PhysicalFieldSetup.returned Q r f xs F ac
  have unit := ok.qUnit
  have len : xs.length=n+2 := (LateMainSourceWordSupport.joint large env hz).1
  have wordReady : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) :=
    LateMainSourceCompleteWord.listed len ok.complete
  have each : ∀pe∈st.factors,∀(t : Block k N Q r (Coins k N Q r) pe.1) (w : Word),
      source k N n Q r f xs fieldBad ds pe.1 t=.row w →
      LateMainSourceReturned.Semantics N pe.1 Q r F w := by
    intro pe mem t w row
    let p:=pe.1
    let i:=PrivateFactorSearchLoop.slot N p
    have pp := (st.valid pe mem).1
    have inPrimes : p∈st.primes := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) mem)
    have tag : Tagged N i p := PrivateFactorSearchLoop.slotTagged (ready.2 p inPrimes)
    obtain ⟨_,e,band,hp⟩:=tag
    have h := guards i e band
    have pe := sourcePrimeData (MainRoutedOwnNative.tagMembership pp hp)
    have pTop : p≤2^topBits N := pe.2.2.trans (top i e band)
    have yTop : y N≤2^topBits N := h.tagAboveSmooth.trans (pe.2.1.le.trans pTop)
    have pQ : p<Q := (pe.2.2.trans h.upperTag).trans_lt (fieldPrimeData hQ).2.1
    have known (q : ℕ) (s : ZMod q) (coin : Coins k N Q r i) (w' : Word)
        (qp : q.Prime) (above : LatePrivateCutoffs.base k N<q) (cap : q≤childCeiling k N i)
        (root : FieldIncidences.isRoot F q s.val) (out : ds i q s coin=.row w') :
        ∀atom∈w',LateInternalReturnedWord.Valid N Q r F atom := by
      let label : Child k N i:=⟨q,(child i q).mpr ⟨qp,above,cap⟩⟩
      let p' := address label
      have goal : FieldIncidences.isRoot F p'.val s.val := root
      have m := LateInternalAtPhysicalRoot.launchEq (internal k N n Q r F) fieldBad N.size.size (route i) p' s coin ()
      have o := congrArg Prod.snd m
      exact internalWord hQ hr (internal k N n Q r F) fieldBad N.size.size (route i) ⟨p',s⟩ coin () w' goal
        (o.symm.trans out)
    exact LateMainSourceReturned.actual i p Q r f xs fieldBad (ds i) t w wordReady pp pTop rough yTop pQ hQ hr
      unit h.childUnderWidth known row
  have result := PrivateWordProduct.actual Q r (Block k N Q r (Coins k N Q r))
    (source k N n Q r f xs fieldBad ds) st.factors bits words
    (fun pe hm t w out=>let h:=each pe hm t w out; ⟨fun a mem=>(h.1 a mem).2.1,h.2⟩) done
  refine ⟨LatePrivateSourceList.recorded f xs fieldBad ds st.factors bits words done,result.1,?_,?_⟩
  · rw [result.2,ready.1]
  · intro pe hm atom am
    obtain ⟨hp,t,returned⟩:=LatePrivateSourceList.trace (Block k N Q r (Coins k N Q r))
      (source k N n Q r f xs fieldBad ds) st.factors bits done pe hm
    have h := (each pe.1 hp t pe.2 returned).1 atom am
    exact ⟨h.1,h.2.2⟩

end LatePrivatePhysicalWord
set_option linter.hashCommand false in
#print axioms LatePrivatePhysicalWord.actual
