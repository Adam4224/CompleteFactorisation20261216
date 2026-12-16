module

public import BitYSetupContent
public import BitYSetupResidue

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open BitXCode (index)
namespace Field
open BitYFeasible BitYPre
open BitYMetadata (Signed)
open MainParentChildIncidences (tapeForm)
namespace Guard


def point (s : Input) : ZMod s.N := PublicAnchorGuards.point s.N s.r s.Q
def term (s : Input) (j : Fin (count s)) : ZMod s.N :=
  (F s j:ZMod s.N)*(j.val:ZMod s.N)*point s^(j.val-1)
def subtotal (s : Input) (i : ℕ) : ZMod s.N := ∑ j ∈ active s i, term s j
def deriv (s : Input) := BitNumericalFieldSetup.derivativeValue s.N (F s) (point s)

theorem point_fast : R input weight Input.N point :=
  modulus.mul (modulus.cast (BitYMetadata.cast arg_r))
    (modulus.inv (modulus.cast (BitYMetadata.cast arg_Q)))

theorem partial_sum : R input weight Input.N (fun s => subtotal s (count s)) := by
  let st := fun (s : Input) i => residue s.N (subtotal s i)
  apply Fast.iterate (x:=st) size small
  · simp only [st,subtotal,none_active,Finset.sum_empty]
    simpa only [Nat.cast_zero] using modulus.nat (.const 0)
  · let e := inputs input count st
    let first := fun u : Index count => u.1
    have base' := BitYFeasible.base input weight count st
    have idx := BitYFeasible.index input st small
    have m : Mod e (fun u => weight (first u)) (fun u => (first u).N) :=
      ⟨fun u => u.1.pos,modN.bind first base'⟩
    have pv : R e (fun u => weight (first u)) (fun u => (first u).N)
        (fun u => point u.1) := Fast.bind first base' point_fast
    have prev : R e (fun u => weight (first u)) (fun u => (first u).N)
        (fun u => subtotal u.1 u.2.val) := BitYFeasible.state input weight count st
    have f := sample first base' (fun u => u.2) idx
    have x := m.mul (m.cast f) (m.nat idx)
    have step := m.mul x (m.pow pv (idx.sub (.const 1))
      ((small.pull first).mono fun u => (Nat.sub_le _ _).trans u.2.isLt.le))
    apply (m.add step prev).output_eq
    intro u
    dsimp only [st,subtotal,first]
    rw [more_active,Finset.sum_insert (show u.2 ∉ active u.1 u.2.val by simp [active])]
    rfl

theorem deriv_fast : R input weight Input.N deriv := by
  apply partial_sum.output_eq
  intro s
  dsimp only
  rw [subtotal,all_active]
  rfl

end Guard
end Field
end
end BitYSetup
#print axioms BitYSetup.Field.Guard.deriv_fast
