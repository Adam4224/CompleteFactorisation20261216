module

public import BitYSetupSample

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


def active (s : Input) (i : ℕ) := Finset.univ.filter fun j : Fin (count s) => j.val < i

theorem none_active (s : Input) : active s 0=∅ := by simp [active]
theorem all_active (s : Input) : active s (count s)=Finset.univ := by
  ext j
  simp [active,j.isLt]
theorem more_active (s : Input) (j : Fin (count s)) :
    active s (j.val+1) = insert j (active s j.val) := by
  ext i
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
  omega

def content (s : Input) (i : ℕ) := (active s i).gcd fun j => (F s j).natAbs

theorem content_le (s : Input) (i : ℕ) : (content s i).size ≤ height s := by
  unfold content
  generalize active s i = a
  induction a using Finset.induction_on with
  | empty => simp
  | @insert j a _ ih =>
    rw [Finset.gcd_insert]
    change (Nat.gcd (F s j).natAbs _).size ≤ height s
    by_cases z : (F s j).natAbs=0
    · rw [z,Nat.gcd_zero_left]
      exact ih
    exact (Nat.size_le_size (Nat.gcd_le_left _ (Nat.pos_of_ne_zero z))).trans
      (Finset.le_sup (f:=fun i => (F s i).natAbs.size) (Finset.mem_univ j))

theorem gcd : Num input weight (fun s => PhysicalFieldSetup.content (F s)) := by
  let st := fun s i => num (content s i)
  have main : Num input weight (fun s => content s (count s)) := by
    refine ⟨height_bound.mono (fun s => content_le s _),?_⟩
    apply Fast.iterate (x:=st) size small
    · simp only [st,content,none_active,Finset.gcd_empty]
      exact Fast.const _
    · let e := inputs input count st
      have prior : Num e (fun u => weight u.1) (fun u => content u.1 u.2.val) :=
        ⟨(height_bound.pull (fun u : Index count => u.1)).mono (fun u => content_le _ _),
          BitYFeasible.state input weight count st⟩
      have term := sample (fun u : Index count => u.1)
        (BitYFeasible.base input weight count st) (fun u => u.2) (BitYFeasible.index input st small)
      apply (term.abs.gcd prior).fast.output_eq
      intro u
      dsimp only [st,content]
      rw [more_active,Finset.gcd_insert]
      rfl
  simpa only [content,all_active,PhysicalFieldSetup.content] using! main

end Guard
end Field
end
end BitYSetup
#print axioms BitYSetup.Field.Guard.gcd
