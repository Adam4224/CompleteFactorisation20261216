module

public import BitYFlagMetadata

@[expose] public section

/-! Uniform polynomial envelope for recomputing the fixed base and
serving a coefficient on demand. -/
namespace BitYFlagPhysical
open BitXCode BitYCost
open BitYFeasible (Small)
open BitYProbeCount (access RNumbers)
open BitYFamily (Lookups)
open BitYFlag (headCost Fits)
open BitYSetup.Field (formBits)
open BitYSetup.Field.Guard (read)
open BitYSeed (natural mainScaleCost auxScaleCost mainSize auxSize)
open BitSeedSelection.IntegerSchedule (mainHeight auxiliaryHeight mainHeight_eq auxiliaryHeight_eq)
open BitNumericalSetupCursor (mainScale auxScale mainScale_eq auxScale_eq)
open BitYBackend (Rate Cost)
open BitYFlagPublic (Visit)
open Filter
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers numbers_exact)
open LateUniformProbeFamily (width)
open LateOpenedFamilyBudget (levels)
open FifthIncoming (fieldPrimes offsets)
open FiniteGaussianCost (radius)
open FifthWindowCase (mainDegree)
open LateAuxiliarySchedule (fieldDegree)
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
noncomputable section
variable {k N n m : ℕ} {X : ℕ→Type}

theorem polynomial {S : Type} {w N n q r : S → ℕ}
    (input : Small w (fun s => (N s).size)) (deg : Small w n)
    (modulus : Small w (fun s => (q s).size)) (arg : Small w (fun s => (r s).size)) :
    Small w (fun s=>headCost (N s) (n s) (q s) (r s)) := by
  have C := Small.const (w:=w)
  obtain ⟨hc,he⟩ := BitYBaseCalls.polynomial input deg modulus arg
  have d := deg.add (C 2)
  have span := (((((modulus.add arg).add d).add input).add d).add (C 2))
  have bits := span.pow (Classical.choose BitYDigit.widths.width)
  have fee := (hc.add ((C 2).mul he)).add
    ((C 1000).mul ((((modulus.add arg).add bits).add deg).add (C 3)))
  have b := ((bits.add modulus).add arg).add (C 4)
  refine (((((hc.add he).add (C 130)).add fee).add b).add (C 130)).mono ?_
  intro s
  change headCost (N s) (n s) (q s) (r s) ≤ BitYBaseCalls.cCharge (N s) (n s) (q s) (r s) +
    BitYBaseCalls.eCharge (N s) (n s) (q s) (r s)+130+BitYBaseCalls.fee (N s) (n s) (q s) (r s) +
      formBits (N s) (n s) (q s) (r s) + 130
  unfold headCost BitYFlag.buildFee BitYBaseCalls.cCharge BitYBaseCalls.eCharge
  omega

theorem head_power : ∃ E : ℕ,∀ N n q r, headCost N n q r≤(N.size+n+q.size+r.size+2)^E := by
  let w := fun z : ℕ×ℕ×ℕ×ℕ=>z.1.size+z.2.1+z.2.2.1.size+z.2.2.2.size
  have h := Small.scale (w:=w)
  have i : Small w (fun z=>z.1.size) := h.mono (by intro z; unfold w; omega)
  have n : Small w (fun z=>z.2.1) := h.mono (by intro z; unfold w; omega)
  have q : Small w (fun z=>z.2.2.1.size) := h.mono (by intro z; unfold w; omega)
  have r : Small w (fun z=>z.2.2.2.size) := h.mono (by intro z; unfold w; omega)
  obtain ⟨e,p⟩ := polynomial (N:=fun z=>z.1) (q:=fun z=>z.2.2.1) (r:=fun z=>z.2.2.2) i n q r
  exact ⟨e,fun N n q r=>p (N,n,q,r)⟩

end
end BitYFlagPhysical
set_option linter.hashCommand false in
#print axioms BitYFlagPhysical.head_power
