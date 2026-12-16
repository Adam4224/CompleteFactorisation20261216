module

public import LateMainSourceSearch
public import LateMainSourceNumericalTree
public import LateRecursiveSourceTree

@[expose] public section

/-! Astra 6.2. At every late main source, the same recursive failure
predicate is used for clean selection and for the executed next call. -/
noncomputable section
namespace LateMainSourceNativeSearch

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily marked)
open MainPrivateGenusLimit (Rough)
open MainRoutedSchedule (Tagged route)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open LateMainSourceFirstStep (Child address)
open LateMainSourceCleanPoint (Bad fails)
open LateMainSourceNorm (Supported)
open LateMainSourceSearch (NextPrice Address run)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open scoped Topology Classical
set_option maxRecDepth 24000
set_option maxHeartbeats 8200000

abbrev bad {k N n : ℕ} (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (i : Fin 5) : Bad (fun q : Child k N i=>q.val) :=
  fun q=>LateRecursiveTree.tree large f N.size.size (route i) (address q)

theorem completed {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(i : Fin 5) (p n : ℕ),Tagged N i p → n+2=mainDegree N →
    ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (Q r : ℕ),
    Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀(xs : List (Option ℤ)),xs.length=n+2 → Supported k N xs →
    ∀ (retained : Bool),
    let f:=base.form Q r
    ¬fails (fun q : Child k N i=>q.val) (bad (k:=k) large base.form i) retained k i p Q r large f xs →
    ∀ (fieldBad : ℤ) {C : Type} [Fintype C] (descend : ∀q : ℕ,ZMod q→C→Outcome N Word),
      NextPrice (k:=k) (bad (k:=k) large base.form i) Q r f xs descend →
      budgetScale N*((univ : Finset (Address k N i p Q r C)).filter
        (fun bits=>(run k N i n p Q r f xs fieldBad descend bits).failedFlag=true)).card≤
      Fintype.card (Address k N i p Q r C) := by
  filter_upwards [LateMainSourceSearch.completed indexed rh grh lpp cp models] with N trial
  intro nz odd rough i p n tag deg G irr mon bd base large Q r hQ hr xs len sup retained f good fieldBad C finite descend next
  have unit : IsUnit (Q:ZMod N) := Classical.not_not.mp (fun u=>good (Or.inl (Or.inl (Or.inl u))))
  have stored (q : Child k N i) (t : ZMod q.val) (root : marked Q r f t xs)
      (num : NumericalPrimeBands.bad q.val) : bad (k:=k) large base.form i q Q r t xs :=
    LateMainSourceNumericalTree.contains large base.form N.size.size (route i) (address q) Q r t xs unit root num
  exact trial odd rough i p n tag deg irr mon bd base large Q r hQ hr xs len sup
    (bad (k:=k) large base.form i) retained good fieldBad descend stored next

end LateMainSourceNativeSearch
set_option linter.hashCommand false in
#print axioms LateMainSourceNativeSearch.completed
