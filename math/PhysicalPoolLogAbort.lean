module

public import PhysicalNativeSetup
public import PhysicalRetainedPost

@[expose] public section

/-! Astra 6.2. The public fields in the post-quota probability law are
the same initialized fields that provide the simultaneous recursive
search coverage, in their original slot order. -/
noncomputable section
namespace PhysicalPoolLogAbort
open Filter Real IntegerInputScales PhysicalNativeSetup PhysicalColumnAllowance
open MainPrivateStoppedDriver MainPrivateScreenScan PrivateAddressedSlots
open KalaiAdaptiveTranscript KalaiCompositeRow KalaiCompositeHalving
open PhysicalPivotCoverage PhysicalRetainedPost PhysicalArchiveHigh
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4600000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) :
  ∀ᶠ N : ℕ in atTop,∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] (_eq : u*v=N),
    MainPrivateGenusLimit.Rough N →
    ∀(X : Context (u*v)) (xm : PhysicalRetainedLedger.admissible X)
      (P : Pool (u*v)) (p : Probes P X xm), P.covers →
    ∀(raw : ℕ) (caps : Caps) (pre : ArrayBook X raw) (shared : Classes u v) (ends : Fin raw→Classes u v),
    let L:=recorded raw caps (tapes X pre) shared ends
    abortMass (data (family P X xm p)) P.fields L≤exp (-H N) := by
  filter_upwards [PhysicalPivotCoverage.original rh grh lpp] with N priced
  intro u v hu hv eq rough X xm P p cover raw caps pre shared ends L
  subst N
  have hit (q : ℕ) (pr : q.Prime) (lo : AuxiliaryExecutedFrame.baseCap (u*v)<q)
      (hi : q≤AuxiliaryPrintedProfile.parentCap AuxiliaryPrintedFieldSupply.first (u*v)) :
      ∃f∈P.fields,(P.slot f).clean q := by
    obtain ⟨f,h⟩:=cover q pr lo hi
    exact ⟨f,allListed P f,h⟩
  exact priced u v rfl rough X xm raw caps pre shared ends P.m P.degree P.binary
    P.monic P.irreducible P.binaryDegree P.slot P.fields (fun f _=>P.admitted f) hit
end PhysicalPoolLogAbort
