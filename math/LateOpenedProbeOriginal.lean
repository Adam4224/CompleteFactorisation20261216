module

public import LateOpenedProbePayoff
public import LateOpenedEpochRate

@[expose] public section

/-! Astra 6.2. The literal probe book and the actual initialized late
epoch give the fixed-tuple lower payoff on the original supported fields. -/
noncomputable section
namespace LateOpenedProbePayoff
open Filter Real FifthWindowCase
open LateAuxiliarySchedule (fieldDegree reserve)
open MainPrivateGenusLimit (Rough)
open LatePrivateSourceCoverage (mask)
open LateMainSourceNativeSearch (bad)
open PrivateWindowMinimum (represented)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open scoped Topology Classical

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 200000

theorem original {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : TargetTriples c)
    (probePos : 0<cProbe) (source : PhysicalProbeSourceLaw.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N →
    ∀ (u v : ℕ) [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],u*v=N → u.Coprime (3*v) →
    ∀n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀ D : Data k (u*v) n m,D.usable →
    let S:=represented (mask (k:=k) true D.large D.main.base.form (bad (k:=k) D.large D.main.base.form) D.z.val)
    (∀forms,D.auxResult=.row forms →
      ¬MainPhysicalPrivateQuota.misses (KalaiCompositeRow.positive (u:=u) (v:=v))
      (KalaiOuterAcceptance.scale_covers (u*v)) S (reserve k/32)) →
    netFloor (u*v)≤mean D := by
  filter_upwards [LateOpenedEpochRate.actual indexed rh grh lpp cp models,
    onPhysicalFields indexed probePos source] with N epoch probes
  intro odd rough u v hu hv nz e cop n m nd md D use S rich
  subst N
  refine probes u v rfl n m nd md D use ?_
  intro forms ret out good cover
  exact epoch odd rough u v rfl cop n m nd md (D.toTuple forms ret out good) cover (rich forms ret)

end LateOpenedProbePayoff
set_option linter.hashCommand false in
#print axioms LateOpenedProbePayoff.original
