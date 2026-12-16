module

public import BitYSetupDriver
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Complete replacement of the charged numerical setup callback.
The projection proofs for the accepted records identify the family
without evaluating analytic proof data or rebuilding polynomial bases. -/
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

open BitDenseSeededWatchdog (exactForm auxAccepted)

abbrev RCharged :=
  Arrow RN fun {k} => Arrow RN fun {N} => Arrow RN fun {n} => Arrow RN fun {m} =>
  Arrow (Erased (NeZero N)) fun [NeZero N] =>
  Arrow (RSeed N n (M N)) fun S => Arrow (RSeed N m (fieldHeight k N)) fun U =>
  Arrow (Erased (64≤N.size)) fun large => Arrow (Erased (0<N.size)) fun jp =>
  Arrow (Erased (0<envSize (M N))) fun env =>
  Arrow (Erased (0<envSize (fieldHeight k N))) fun pool =>
  Arrow (Erased (∀ i : FieldSlot N.size, NativeMixedPrepared.Family.width (N:=N) i≤width N))
    fun widths =>
  Arrow (Erased RiemannHypothesis) fun _ => Arrow (Erased CharacterAbel.GRH) fun _ =>
  Arrow (Rows n m) fun p =>
  Arrow (Erased (RoughSourcedProbeCursor.Certificate S U large jp env pool p)) fun ok =>
  Arrow RN fun _ => Arrow (RL RB) fun _ =>
  Arrow (RNext (RoughSourcedProbeCursor.data S U large jp env pool widths p ok)) fun _ =>
  RCharge N

theorem charged (installed : reportProgram=reportCode) (ρ : T) :
    Realizes RCharged (@BitChargedSetup.charged) program ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro inst _ rfl
  apply Realizes.lam
  intro S s _
  apply Realizes.lam
  intro U u _
  apply Realizes.lam
  rintro large _ rfl
  apply Realizes.lam
  rintro jp _ rfl
  apply Realizes.lam
  rintro e _ rfl
  apply Realizes.lam
  rintro pool _ rfl
  apply Realizes.lam
  rintro widths _ rfl
  apply Realizes.lam
  rintro rh _ rfl
  apply Realizes.lam
  rintro grh _ rfl
  apply Realizes.lam
  intro p r hr
  apply Realizes.lam
  rintro ok _ rfl
  apply Realizes.lam
  rintro A _ rfl
  apply Realizes.lam
  intro bits b hb
  rw [input_eq hb]
  apply Realizes.lam
  intro next t ht
  let D := RoughSourcedProbeCursor.data S U large jp e pool widths p ok
  refine result (D:=D) (N:=N) (n:=n) (m:=m) (A:=A) (bits:=bits)
    (p:=p) (next:=next) ?_ ok.size
    (exactForm S U large jp e pool widths p ok)
    (auxAccepted S U large jp e pool widths p ok) installed hr ht
    (NativeLiteralPrimeTest.correct rh grh)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end BitYSetup
#print axioms BitYSetup.charged
