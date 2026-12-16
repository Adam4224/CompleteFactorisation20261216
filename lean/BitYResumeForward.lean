module

public import BitYResumeRequest
public import BitYExecutePass

@[expose] public section

/-! Bridge the typed source record and the evaluated report to the
actual fourteen-argument continuation, without an extra result axiom. -/
namespace BitYResume
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7400000
open BitYFlag (RData AuxCalls PricedProbe)
open BitYFamily (Lookups)
open BitYProbeCount (access)
open BitYSetup (Installed σ)
open BitYBaseCalls (Coefficients)
open LateOpenedProbePayoff (Data)
open RoughFieldProbeComposition (Records)
open BitIntegerProbeCursor (recordForm)
open BitYBackend (Rate Cost)
open Filter

open BitYExecute (Pass cap hook)
variable {k N n m A : ℕ} [NeZero N] {w : List Bool} {ρ x y : T}

theorem forward (guard : BitPublicAttempt.guard k N = true) (pay : ∀ q : Request k N, q.Paid A)
    (dn : n+2=FifthWindowCase.mainDegree N) (dm : m+2=LateAuxiliarySchedule.fieldDegree k N)
    (P : Pass k N n m w ρ x y) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    P.Paid rh grh (A+500) := by
  let e := cap hook P.r (.bits P.t) ρ
  have rows := (BitYSetup.assembled (b:=n+m) (by omega) (by omega)
    (BitYSetup.produced P.produced)).1
  obtain ⟨data,main,other,aux⟩ := object (ρ:=e) P.ready.widths (P.cert rh grh)
    P.loaded.config P.loaded.input P.loaded.main P.loaded.aux P.loaded.left P.loaded.right
    rfl P.sx P.sy P.hx P.hy rows P.built.value
  have slots : Slots k N n m P.u P.capture :=
    ⟨P.loaded.config,P.loaded.input,P.loaded.main,P.loaded.aux,rfl⟩
  intro tab out bits u v hit _ repr ev
  have priced := BitYFlag.probed_access tab hit ev
  have hv := BitYPhase.bits_eq repr
  subst v
  let q : Request k N := {
    n, m, dn, dm, guard, D := P.D rh grh, rh, grh, p := P.p, size := (P.cert rh grh).size,
    same := P.same rh grh, aux := P.aux rh grh, g := P.u, data, main, other, tapes := aux,
    r := P.r, installed := tab, out, u, fast := priced, bits, ρ := P.capture, slots }
  exact q.charged (pay q)

end
end BitYResume
#print axioms BitYResume.forward
