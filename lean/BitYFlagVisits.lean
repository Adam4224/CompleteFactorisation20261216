module

public import BitYFlagPublicCount

@[expose] public section

/-! Reached public visits use precisely the private transcript and suffix
that led to the pivot queue. Only row replies enter the sparse bound. -/
namespace BitYFlagPublic
open BitXCode BitYCost
open BitYFlag (RData RPublic RFamily PricedProbe AuxCalls)
open BitYPublic (RRows)
open BitYPublic.Fields (RDraw RBads RForms)
open BitYProbeCount (access RNumbers lambdas)
open BitYFamily (I Q Lookups)
open BitYSparseCode (push idx)
open BitXCode (index)
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateUniformProbeFamily (width)
open BitPublicPivotCursor (draws auxSlot)
open BitPublicPivotDebit (SourceForm)
open BitPublicSparseReserve (markWidthWith)
open NativePhysicalPrepared (Returned)
open ReachedPublicCursor (Public)
open BitXUncut (readPublic)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 31000
noncomputable section
variable {k N n m K L : ℕ} [NeZero N] {D : Data k N n m} {out : D.Probes}
  {a : FieldSlot N.size→ProbeNumbers} {known : ∀ i,a i=numbers (D.P i) (width N)}
  {log : Returned (LatePrivateCutoffs.raw k N)} {forms : SourceForm D}
  {d u b g x ρ go : T} {bits : List Bool}

open BitYPublic
open BitAuxiliaryNumberSchedule (mount)
open BitPublicResidentField (family)
open BitPublicSparseReserve (pack)
open BitPublicPaidTerminal (numericalRows)
variable {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {run : T}
  {J W own depth M : ℕ}

open Filter IntegerInputScales Real
open LateAuxiliarySchedule (base fieldDegree)
open FifthWindowCase (mainDegree)
open BitPublicFinalCursor (readSlotsWith)
open BitYBackend (Rate Cost)
variable {X : ℕ→Type} {j : Cost X}

structure Visit (k N : ℕ) where
  [nz : NeZero N]
  n : ℕ
  m : ℕ
  dn : n+2=mainDegree N
  dm : m+2=fieldDegree k N
  D : Data k N n m
  out : D.Probes
  a : FieldSlot N.size→ProbeNumbers
  known : ∀ i,a i=numbers (D.P i) (width N)
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  forms : SourceForm D
  same : ∀ i,forms i=BitPublicPivotDebit.auxForm D i
  log : Returned (LatePrivateCutoffs.raw k N)
  bits : List Bool
  prev : ∃ pos input shared obs kept scalars,
    BitPrivatePaidPublic.capture D a rh grh pos input =
      (some (shared,.returned obs kept .rows scalars),bits) ∧
    readSlotsWith k N kept=some log

namespace Visit

def outcome (v : Visit k N) :=
  letI := v.nz
  result v.D v.rh v.grh v.a v.forms v.log v.bits

def payment (v : Visit k N) (J : ℕ) :=
  letI := v.nz
  extra v.D v.out v.a v.known v.log J v.outcome

def bill (v : Visit k N) (L K W own depth M J : ℕ) :=
  letI := v.nz
  total v.D v.out v.a v.known v.rh v.grh v.forms v.log v.bits L K W own depth M J

def sparse (v : Visit k N) :=
  letI := v.nz
  ∃ ws tail, v.outcome=some (.row ws,tail)

def backend (v : Visit k N) (h : v.sparse) : BitYBackend.Call k N := by
  letI := v.nz
  let ws := Classical.choose h
  let tail := Classical.choose (Classical.choose_spec h)
  have eq : v.outcome=some (.row ws,tail) := Classical.choose_spec (Classical.choose_spec h)
  refine ⟨v.n,v.m,v.dn,v.dm,v.D,v.out,v.rh,v.grh,v.a,v.known,v.forms,v.log,ws,tail,?_,[]⟩
  obtain ⟨pos,input,shared,obs,kept,scalars,p,q⟩ := v.prev
  refine ⟨pos,input,shared,obs,kept,scalars,v.bits,p,q,?_⟩
  unfold BitPublicPivotDebit.pivot
  rw [BitPublicPivotCursor.memo_value]
  exact eq

def rowPrice (x : BitYBackend.Call k N) (J : ℕ) :=
  1 + (BitYFlag.elapsed x.F x.archive.privateRows x.archive.pivotRows x.mark J
    (BitFlagScan.scan x.F x.archive.privateRows x.archive.pivotRows).1 + 100)

omit [NeZero N] in
theorem matched (v : Visit k N) (h : v.sparse) (J : ℕ) :
    v.payment J=rowPrice (v.backend h) J := by
  let _ := v.nz
  have eq : v.outcome=some (.row (v.backend h).ws,(v.backend h).tail) :=
    Classical.choose_spec (Classical.choose_spec h)
  unfold payment
  rw [eq]
  rfl

omit [NeZero N] in
theorem early (v : Visit k N) (h : ¬v.sparse) (J : ℕ) : v.payment J ≤ 41 := by
  let _ := v.nz
  unfold payment
  cases eq : v.outcome with
  | none => exact Nat.zero_le _
  | some p =>
    obtain ⟨p,tail⟩ := p
    cases p with
    | row ws => exact (h ⟨ws,tail,eq⟩).elim
    | failed | factor => exact le_rfl

end Visit

end
end BitYFlagPublic
set_option linter.hashCommand false in
#print axioms BitYFlagPublic.Visit.matched
