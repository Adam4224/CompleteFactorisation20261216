module

public import LatePrivateQuota
public import LatePrivateColumnBudget

@[expose] public section

/-! Astra 6.2. The printed physical column page bound on the original
shared-class and exact late private arrays. -/
noncomputable section
namespace LatePrivateQuotaFromColumns
open Filter Real Finset IntegerInputScales FifthWindowCase
open MainRoutedSchedule (Tagged)
open MainPrivateScreenReports (cutoff)
open MainPrivateStoppedDriver MainPrivateQuotaRun MainPrivateEpochSuccess MainPrivateStoppedClassLaw
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open LatePrivateCutoffs (raw caps)
open LatePrivateQuota (mean error)
open LateAuxiliarySchedule (reserve)
open NativeMixedLedger
open scoped Topology Classical BigOperators
set_option maxHeartbeats 6400000
set_option maxRecDepth 23000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem sharedMass {b : ℕ} (hK : cap (u*v)≤2^b) (S : Finset (Reduced (u*v))) :
    1/(MainPrivateGenusLimit.squareMapCard (u*v):ℝ)≤singleMass hK (GoodShared S) := by
  letI := MainFivePrivateClasses.quadraticDomain (positive (u:=u) (v:=v))
  letI := MainPrivateSharedDraw.finiteClasses (positive (u:=u) (v:=v))
  have size : (MainPrivateSharedClass.torsion (MainPrivateSharedDraw.G (u*v))).card =
      MainPrivateGenusLimit.squareMapCard (u*v) := by
    rw [MainPrivateGenusLimit.squareMapCard_eq positive,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun x : MainPrivateSharedDraw.G (u*v)=>x^2=1)).symm
  have prob := (MainPrivateSharedDraw.joint positive hK S).1
  rw [size] at prob
  change _≤singleMass hK (fun c : Classes u v=>classEquiv.symm c∈MainPrivateSharedDraw.good positive S)
  rw [mass_reduced]
  exact prob

theorem actual {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
    ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)],∀ (_eq : u*v=N) (b : ℕ) (hK : cap (u*v)≤2^b)
      (S : Finset (Reduced (u*v))) (count : ℕ) (F : Family (u*v) count),
      count≤N.size → (∀j,2*(F.level j+2)≤N.size) →
      (∀j i,((F.proposal j).form i).natAbs≤N) →
      (∀j,F.bad j=NativeProbeParameters.bad (F.proposal j)) →
      (∀j,F.probeCount j=NativeProbePrintedBudget.printedCount N.size (F.level j+2) (NativeProbeParameters.H (F.proposal j))) →
      ¬MainPhysicalPrivateQuota.misses positive hK S (reserve k/32) →
      let pages:=LatePrivateColumnBudget.pages F k
      let C:=caps k (u*v) pages
      ∀{W : Type} (tapes : PublicTapes u v W) (I : Classes u v),GoodShared S I →
        1-(error k N+physicalEventMass hK (fun t : Fin (raw k (u*v))→Classes u v =>
          ¬GoodTape tapes (covered S) (endpointClasses I t) [])) ≤
        physicalEventMass hK (fun t=>profitable (recorded (raw k (u*v)) C tapes I (endpointClasses I t)).result) := by
  filter_upwards [LatePrivateQuota.native indexed rh grh,LatePrivateColumnBudget.actual
    ((by decide : 12≤15).trans indexed),MainRoutedSchedule.windowBounds] with N quota columns bounds
  intro odd rough u v hu hv eq b hK S n F num deg height bad probes fit pages C W tapes I good
  subst N
  obtain ⟨p0,price⟩:=columns n F num deg height bad probes
  obtain ⟨room,cap⟩:=quota odd rough u v rfl b hK S pages p0 price fit I good
  have cutoffBound (j : Fin 5) p (h : Tagged (u*v) j p) : p≤cutoff (u*v) j :=
    MainPrivateScreenRepresented.bound_cutoff (fun i s b=>(bounds i s b).2) h
  exact (sub_le_sub_left (add_le_add_left cap _) 1).trans
    (LatePrivateQuota.reached hK S pages tapes I cutoffBound room)

end LatePrivateQuotaFromColumns
set_option linter.hashCommand false in
#print axioms LatePrivateQuotaFromColumns.sharedMass
set_option linter.hashCommand false in
#print axioms LatePrivateQuotaFromColumns.actual
