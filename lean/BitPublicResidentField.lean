module

public import Batteries.Tactic.OpenPrivate
public import BitPublicSparseReserve
public import BitNumericalSetupCursor

@[expose] public section

/-! Astra 6.2. Supply the public continuation with the field determined
by its retained main or auxiliary draw and the installed probe table. -/
namespace BitPublicResidentField
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (Family FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedFamilyBudget (levels)
open BitIntegerProbeCursor (recordForm_value)
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m)

/-- The retained coordinates and coefficient tape are runtime fields.
The four mathematical certificates of a proposal erase. -/
def proposal : (i : FieldSlot N.size) → Proposal N (levels n m i)
  | none =>
    let z := D.z.val
    ⟨z.1.1,z.1.2,(FifthSourcePairCase.fixed n z.1.1 z.1.2 (D.main.base.c z.1.1 z.1.2) (D.main.base.e z.1.1 z.1.2)),z.2,
      (D.P none).anchor,(D.P none).binary,(D.P none).binaryMonic,(D.P none).binaryDegree⟩
  | some i =>
    let z := (D.aux i).val
    ⟨z.1.1,z.1.2,(FifthSourcePairCase.fixed m z.1.1 z.1.2 (D.auxSeed.base.c z.1.1 z.1.2) (D.auxSeed.base.e z.1.1 z.1.2)),z.2,
      (D.P (some i)).anchor,(D.P (some i)).binary,(D.P (some i)).binaryMonic,(D.P (some i)).binaryDegree⟩

theorem proposal_eq : proposal D=D.P := by
  funext i
  cases i <;> rfl

variable (out : D.Probes) (a : FieldSlot N.size → ProbeNumbers)
  (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))

def assemble (p : (i : FieldSlot N.size)→Proposal N (levels n m i)) (same : p=D.P) :
    Family N N.size where
  level := levels n m
  proposal := p
  bad := fun i=>(a i).bad
  probeCount := fun i=>(a i).count
  probes := fun i j=>
    have count := (congrArg ProbeNumbers.count (known i)).trans
      (RoughReachedSetupData.numbers_exact (D.P i) _).2.2.2.2.1
    cast (congrArg (fun q : Proposal N _=>SignedCertificates.Probe q.f) (congrFun same i).symm)
      (out i ⟨j.val, count ▸ j.isLt⟩).val

def family : Family N N.size := assemble D out a known (proposal D) (proposal_eq D)

theorem prepared_family (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) :
    family D out a known=(BitPublicSparseReserve.preparedWith D out rh grh rows a known).1 := by
  have replace (p : (i : FieldSlot N.size)→Proposal N (levels n m i)) (same : p=D.P) :
      assemble D out a known p same=(BitPublicSparseReserve.preparedWith D out rh grh rows a known).1 := by
    subst p
    rfl
  exact replace (proposal D) (proposal_eq D)

/-- Identify what any downstream consumer sees, with no assumption on
the probe values and no second execution of the field draw. -/
theorem continuation {α : Type} (next : Family N N.size→α)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) :
    next (family D out a known)=next (BitPublicSparseReserve.preparedWith D out rh grh rows a known).1 :=
  congrArg next (prepared_family D out a known rh grh rows)

section Initialized
open LateOpenedFieldColumns (Seed)
open RoughFieldProbeComposition (Records)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
variable (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
  (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
  (widths : ∀ i : FieldSlot N.size,NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)
  (p : Records n m) (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p)
local notation "data" => RoughSourcedProbeCursor.data S T large jp env pool widths p ok

/-- Specialize the same constructor to the actual accepted setup records. -/
def initialized (probes : (data).Probes) («meta» : FieldSlot N.size→ProbeNumbers)
    (hm : ∀i,«meta» i=RoughReachedSetupData.numbers ((data).P i) (LateUniformProbeFamily.width N)) :
    Family N N.size := family data probes «meta» hm

theorem initialized_eq (probes : (data).Probes) («meta» : FieldSlot N.size→ProbeNumbers)
    (hm : ∀i,«meta» i=RoughReachedSetupData.numbers ((data).P i) (LateUniformProbeFamily.width N))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) :
    initialized S T large jp env pool widths p ok probes «meta» hm =
      (BitPublicSparseReserve.preparedWith data probes rh grh rows «meta» hm).1 :=
  prepared_family data probes «meta» hm rh grh rows

/-- The accepted numerical setup itself supplies the certificate. Its
stored coefficient function agrees with the public field in every slot. -/
theorem reached (test : ℕ→Bool) (correct : ∀q,test q=true ↔ q.Prime)
    (bits tail : List Bool) (hit : BitNumericalSetupCursor.run test S T bits=some (.row p,tail)) :
    ∃ cert : RoughSourcedProbeCursor.Certificate S T large jp env pool p,
      let d := RoughSourcedProbeCursor.data S T large jp env pool widths p cert
      ∀ (probes : d.Probes) («meta» : FieldSlot N.size→ProbeNumbers)
        (hm : ∀i,«meta» i=RoughReachedSetupData.numbers (d.P i) (LateUniformProbeFamily.width N))
        (i : FieldSlot N.size),
        ((initialized S T large jp env pool widths p cert probes «meta» hm).proposal i).form =
          BitIntegerProbeCursor.recordForm p cert.size i := by
  have seen := (BitNumericalSetupCursor.run_eq test S T (Nat.pos_of_ne_zero (NeZero.ne N)) bits).symm.trans hit
  let cert := RoughSourcedProbeCursor.certify test correct S T large jp env pool seen
  refine ⟨cert,?_⟩
  intro d _probes «meta» _hm i
  change (proposal d i).form=_
  rw [proposal_eq]
  exact (recordForm_value S T large jp env pool widths p cert i).symm
end Initialized

end BitPublicResidentField
set_option linter.hashCommand false in
#print axioms BitPublicResidentField.prepared_family
set_option linter.hashCommand false in
#print axioms BitPublicResidentField.initialized_eq
set_option linter.hashCommand false in
#print axioms BitPublicResidentField.reached
