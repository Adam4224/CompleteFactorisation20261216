module

public import LatePrivateSourceListCode
public import LateMainSourceNativeSearch

@[expose] public section

/-! Astra 6.2. The literal retained reduced norm is dispatched through the
five window addresses. Each encounter has an independent finite block,
and reached outputs retain the exact verified prime powers. -/
noncomputable section
namespace LatePrivateSourceList

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily marked)
open MainPrivateGenusLimit (Rough)
open MainRoutedSchedule (Tagged)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open MainPrivateScreenReports (State launchable)
open LateMainSourceFirstStep (Child)
open LateMainSourceCleanPoint (Bad fails)
open LateMainSourceNorm (Supported)
open LateMainSourceSearch (NextPrice Address run)
open LateMainSourceNativeSearch (bad)
open PrivateFactorSearchLoop (slot)
open PrivateWindowMinimum (represented)
open LatePrivateSourceCoverage (mask)
open KalaiClassLaw (Reduced)
open NativeLateMainJointLaw (Tape)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open scoped Topology Classical
set_option maxRecDepth 25000
set_option maxHeartbeats 9500000

theorem completed {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(n : ℕ),n+2=mainDegree N →
    ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (z : Tape),
    z.1.1∈fieldPrimes (M N) → z.1.2∈offsets (M N) → z.2.length=n+2 → Supported k N z.2 →
    ∀(retained : Bool) (a : Reduced N),
    a∈represented (mask (k:=k) retained large base.form (bad (k:=k) large base.form) z) →
    ∀s : State a.a,launchable N s → a.a≤N →
    ∀ (fieldBad : ℤ) {C : Fin 5→Type} [∀i,Fintype (C i)]
      (descend : ∀(i : Fin 5) (q : ℕ),ZMod q→C i→Outcome N Word),
    (∀i,NextPrice (k:=k) (bad (k:=k) large base.form i) z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2 (descend i)) →
    budgetScale N*((univ : Finset (Tapes k N z.1.1 z.1.2 C s.factors)).filter
      (fun ts=>(execute k N n z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2 fieldBad descend s.factors ts).failedFlag=true)).card≤
    N.size*Fintype.card (Tapes k N z.1.1 z.1.2 C s.factors) := by
  filter_upwards [LateMainSourceNativeSearch.completed indexed rh grh lpp cp models,LatePrivateSearchTag.actual]
    with N localSearch tag
  intro nz odd rough n deg G irr mon bd base large z hQ hr len support retained a ha s ready cap fieldBad C finite descend next
  have per (pe : ℕ×ℕ) (hp : pe∈s.factors) :
      budgetScale N*((univ : Finset (Block k N z.1.1 z.1.2 C pe.1)).filter
        (fun ts=>(source k N n z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2 fieldBad descend pe.1 ts).failedFlag=true)).card≤
      Fintype.card (Block k N z.1.1 z.1.2 C pe.1) := by
    have pp := (s.valid pe hp).1
    have dv : pe.1∣a.a := by
      rw [←ready.1]
      exact (MainPrivateScreenReports.factor_support s.factors s.valid pp).mp (List.mem_map_of_mem (f := Prod.fst) hp)
    obtain ⟨which,_,clean⟩:=tag retained large base.form (bad (k:=k) large base.form) z ha pp dv
    exact localSearch odd rough (slot N pe.1) pe.1 n which deg irr mon bd base large z.1.1 z.1.2 hQ hr z.2 len support
      retained clean fieldBad (descend (slot N pe.1)) (next (slot N pe.1))
  have cost := PrivateFactorSearchLoop.debit (Block k N z.1.1 z.1.2 C)
    (source k N n z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2 fieldBad descend) (budgetScale N) s.factors per
  exact cost.trans (Nat.mul_le_mul_right _ ((PrivateFactorSearchLoop.launchedLength s ready).trans (Nat.size_le_size cap)))

end LatePrivateSourceList
set_option linter.hashCommand false in
#print axioms LatePrivateSourceList.completed
set_option linter.hashCommand false in
#print axioms LatePrivateSourceList.recorded
