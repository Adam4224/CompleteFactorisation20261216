module

public import LatePhysicalPrivatePrices
public import LatePrivateQuotaEpoch
public import LateOpenedFamilyBudget
public import LatePrivateRepresentedSupply

@[expose] public section

/-! Astra 6.2. The corrected six counters and the actual recursive factor-list
machine are used by the same stopped driver.  The public quota is computed
from the supported pre-row field proposals and their literal probe counts. -/
noncomputable section
namespace LatePhysicalPrivateEpoch
open Filter Finset Real IntegerInputScales FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open NativeLateMainJointLaw (Tape law accepted)
open LateOpenedFieldColumns (Seed count family)
open LateOpenedFamilyBudget (proposals fromAux fromMain AuxDraw)
open LateAuxiliarySchedule (reserve fieldHeight fieldDegree)
open LateAddressedSlots (ArrayBook tapes)
open LatePrivateArray (physicalWeight)
open LatePrivateCutoffs (raw caps)
open PrivateWindowMinimum (represented)
open LatePrivateSourceCoverage (mask)
open LateMainSourceNativeSearch (bad)
open MainPrivateStoppedDriver MainPrivateQuotaRun MainPrivateEpochSuccess MainPrivateStoppedClassLaw
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open MainPrivateGenusLimit (Rough)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open OriginalFieldLaw FiniteExpectation
open scoped Classical Topology BigOperators
set_option maxRecDepth 24000
set_option maxHeartbeats 9600000
set_option synthInstance.maxSize 4096

theorem reached {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (ell : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N →
    ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],u*v=N →
    ∀n m : ℕ,n+2=FifthWindowCase.mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀(S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v)))
      (pool : 0<envSize (fieldHeight k (u*v)))
      (z : {z : Tape // z∈(law k (u*v) (M (u*v)) (n+2) large env).support})
      (aux : Fin (u*v).size→AuxDraw k (u*v) m jp pool),
    accepted (N:=u*v) S.base.form z.val →
    let keys:=represented (mask (k:=k) true large S.base.form (bad (k:=k) large S.base.form) z.val)
    let hK:=KalaiOuterAcceptance.scale_covers (u*v)
    ¬MainPhysicalPrivateQuota.misses (KalaiCompositeRow.positive (u:=u) (v:=v)) hK keys (reserve k/32) →
    let P:=proposals (fromMain S large env z) (fun i=>fromAux T jp pool (aux i))
    ∀probes : (i : NativeMixedLedger.FieldSlot (u*v).size)→Fin (count (P i))→SignedCertificates.Probe (P i).f,
    let F:=family P probes
    let X:=LatePrivateRowTrace.engine k (u*v) n z.val.1.1 z.val.1.2 (S.base.form z.val.1.1 z.val.1.2) z.val.2 (F.bad none)
    let C:=caps k (u*v) (LatePrivateColumnBudget.pages F k)
    ∀I : Classes u v,GoodShared keys I →
      1-(LatePrivateQuota.error k (u*v)+exp (-H (u*v)))≤
        ∑ b : ArrayBook k X (raw k (u*v)),physicalWeight X b*physicalEventMass hK
          (fun t=>profitable (recorded (raw k (u*v)) C (tapes X b) I (endpointClasses I t)).result) := by
  filter_upwards [LatePrivateQuotaEpoch.reached late rh grh,LatePhysicalPrivatePrices.actual late rh grh lpp cp ell,
    LateOpenedFamilyBudget.raw late] with N quota prices budget
  intro odd rough u v hu hv nz eq
  subst N
  intro n m dn dm S T large jp env pool z aux ok keys hK supply P probes F X C I good
  have localPrice:=prices odd rough n dn S.irreducible S.monic S.degree S.base large env z.val z.property ok (F.bad none)
  have bound:=budget n m dn dm S T large jp env pool z aux probes
  exact quota odd rough u v rfl hK keys X (LatePrivateColumnBudget.pages F k) bound.1 bound.2 supply localPrice I good

end LatePhysicalPrivateEpoch
set_option linter.hashCommand false in
#print axioms LatePhysicalPrivateEpoch.reached
