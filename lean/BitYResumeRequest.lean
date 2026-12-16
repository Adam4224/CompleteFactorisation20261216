module

public import BitYResumeSource
public import BitYResumeLink

@[expose] public section

/-! Inputs and concrete arguments to the post-probe continuation.
Both layers of probe access and the auxiliary field accessor have
receipts in addition to their source relations. -/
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

structure Request (k N : ℕ) where
  [nz : NeZero N]
  guard : BitPublicAttempt.guard k N = true
  n : ℕ
  m : ℕ
  dn : n+2 = FifthWindowCase.mainDegree N
  dm : m+2 = LateAuxiliarySchedule.fieldDegree k N
  D : Data k N n m
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  p : Records n m
  size : p.2.length=N.size
  same : ∀ i, recordForm p size i=(D.P i).form
  aux : ∃ fs,D.auxResult=.row fs
  g : T
  data : RData k N n m D g
  main : Coefficients N n g.left
  other : Coefficients N m g.right.left
  tapes : AuxCalls D g (access N.size+500)
  r : T
  installed : Installed p size r (BitYSetup.cost N n m N.size (250*(N.size+1)^2)) (250*(N.size+1)^2)
  out : D.Probes
  u : T
  fast : Lookups (PricedProbe D.P) (access N.size+15) out u
  bits : List Bool
  ρ : T
  slots : Slots k N n m g ρ

namespace Request
variable {k N : ℕ} (q : Request k N)

include q in
/-- The public guard has already passed before this continuation is reached. -/
theorem odd : Odd N := by
  have h := ((BitYSeed.guardEq k N).mp q.guard).1
  exact ⟨N/2,by omega⟩

def payload := σ N q.n q.m q.r
noncomputable def entry := frame k N q.n q.m q.g q.u q.payload (.bits q.bits) q.ρ
def Paid (A : ℕ) := ∃ y, Within (route capture finish) q.entry y A

theorem charged {A : ℕ} (h : q.Paid A) :
    ∃ y, BitYSetup.NextCalls (.pair (curry 6 start) q.ρ) q.u q.payload (.bits q.bits) y (A+500) := by
  obtain ⟨y,call⟩ := h
  exact ⟨y,nextCalls q.slots call⟩

end Request
end
end BitYResume
#print axioms BitYResume.Request.charged
