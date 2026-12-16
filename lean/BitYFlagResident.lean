module

public import BitYFlagSource
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Normalize the resident family once, keeping the data in its probe
table definitionally aligned with the installed lookup functions. -/
namespace BitYFlag
open BitXCode BitYCost
open NativeMixedLedger (Family FieldSlot)
open BitYSetup (RSeed)
open BitYProbeCount (RProposal RNumbers FinCalls)
open BitYFamily (I Q slot Lookups)
open LateOpenedProbePayoff (Data)
open LateOpenedFamilyBudget (levels)
open NativeLateMainJointLaw (Tape)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateUniformProbeFamily (width)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open BitPublicResidentField (family)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000
noncomputable section

open BitPublicResidentField (assemble)
open BitYProbeCount (access)
variable {N n k m C : ℕ} [NeZero N] {D : Data k N n m} {out : D.Probes}
  {a : FieldSlot N.size→ProbeNumbers} {known : ∀ i,a i=numbers (D.P i) (width N)}
  {u : T}

theorem actual (D : Data k N n m) (out : D.Probes) (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=numbers (D.P i) (width N)) :
    family D out a known=assemble D out a known D.P rfl := by
  have h (p : (j : FieldSlot N.size)→Proposal N (levels n m j)) (hp : p=D.P) :
      assemble D out a known p hp=assemble D out a known D.P rfl := by
    subst p
    rfl
  exact h _ _

theorem index_size (D : Data k N n m) (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=numbers (D.P i) (width N)) (j : FieldSlot N.size) :
    (a j).count=NativeProbeIdealField.count (D.P j) :=
  (BitYFamily.exactAt D.P a j (known j)).count

theorem probe_read (known : ∀ i,a i=numbers (D.P i) (width N))
    (h : Arrow (I N.size) (Q D.P) out u) :
    let F := assemble D out a known D.P rfl
    Arrow (I N.size) (fun j=>Arrow (RF (F.probeCount j))
      (fun _=>RProbe (F.proposal j))) F.probes u := by
  intro F j x hj
  obtain ⟨v,ev,hv⟩ := h j x hj
  refine ⟨v,ev,?_⟩
  intro i t ht
  let r : Fin (NativeProbeIdealField.count (D.P j)) :=
    ⟨i.val,(index_size D a known j) ▸ (show i.val<(a j).count from i.isLt)⟩
  exact hv r t ht

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.probe_read
