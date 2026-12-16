module

public import MainPrivateStoppedDriver

@[expose] public section

/-! Astra 6.2. The checked ledger is supplied from the stopped
public log. Its endpoint binding is extracted from the observed slots. -/
noncomputable section
namespace MainPrivateObservedLedger
open Finset KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open KalaiAdaptiveTranscript KalaiPhysicalPrivateRow MainPrivateStoppedDriver
open PublicDependencyLedger SelectedFieldColumns RamifiedTranslation
open scoped Classical
set_option maxRecDepth 15500
set_option maxHeartbeats 2300000

theorem observed_value {Obs Row Result : Type*} {n : ℕ} (D : Driver Obs Row Result n)
    (data : Fin n → Obs) {i : Fin n} {o : Obs}
    (hit : (i,o)∈(run D data).observations) : o=data i := by
  induction D generalizing o with
  | done _ => simp [run] at hit
  | @next n keep step ih =>
    rw [run] at hit
    rcases List.mem_cons.mp hit with h|h
    · have t : i=0 := congrArg Prod.fst h
      have e : o=data 0 := congrArg Prod.snd h
      exact e.trans (congrArg data t.symm)
    · obtain ⟨⟨j,x⟩,hj,e⟩ := List.mem_map.mp h
      have he : j.succ=i := congrArg Prod.fst e
      have xe : x=o := congrArg Prod.snd e
      exact xe.symm.trans ((ih (data 0) (fun j => data j.succ) hj).trans (congrArg data he))

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
variable {FieldIndex Aux B Payload Result : Type*} {K Atom Probe : FieldIndex→Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

/-- The marked solver and pivot continuation return a checked plan
with a binding to each observed immutable slot. Its type needs no
class array or endpoints from unvisited slots. -/
structure ObservedOutput {n : ℕ} (L : Log (NormRep u v) Payload Result n) where
  ledger : Ledger (u*v) FieldIndex (Sum (Fin n) Aux) B K Atom Probe
  rows : Finset (Sum (Fin n) Aux)
  mark : Sum (Fin n) Aux
  checked : checkSelection ledger rows (privateRows L) mark = true
  setup : ∀ j ∈ ledger.fields, Prepared (ledger.field j)
  usable : ∀ j ∈ ledger.fields, SignedCertificates.Usable (ledger.field j).beta (ledger.field j).f
    (ledger.field j).A (ledger.field j).keep (ledger.field j).probes
  endpoint : ∀ i : selectedPrivate rows (privateRows L),
    ∃ obs : NormRep u v,(taggedSource L rows i,obs)∈L.observations ∧
      (ledger.value i : A u v)=obs.norm
  auxiliaryRows : ∀ i ∈ rows, i ∉ privateRows L → (ledger.value i : A u v)=1

def fromObserved {n : ℕ} (D : Driver (NormRep u v) Payload Result n) (ends : Fin n → Classes u v)
    (out : ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K)
      (Atom:=Atom) (Probe:=Probe) (run D (canonical ∘ ends))) :
    LedgerOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K)
      (Atom:=Atom) (Probe:=Probe) ends (run D (canonical ∘ ends)) := by
  refine ⟨out.ledger,out.rows,out.mark,out.checked,out.setup,out.usable,?_,out.auxiliaryRows⟩
  intro i
  obtain ⟨obs,seen,eq⟩ := out.endpoint i
  exact eq.trans (congrArg (fun z : NormRep u v => (z.norm : A u v)) (observed_value D (canonical ∘ ends) seen))

def exactObservedSelector {n : ℕ} (D : Driver (NormRep u v) Payload Result n)
    (solver : ∀ L : Log (NormRep u v) Payload Result n,
      Option (ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K)
        (Atom:=Atom) (Probe:=Probe) L)) :
    Selector (u:=u) (v:=v) (ι:=Fin n) (FieldIndex:=FieldIndex) (Row:=Sum (Fin n) Aux)
      (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) :=
  selectorFromDriver D (fun ends => (solver (run D (canonical ∘ ends))).map (fromObserved D ends))

theorem exact_trace_half {n k : ℕ}
    (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v)) (shared : Classes u v)
    (D : Driver (NormRep u v) Payload Result n)
    (solver : ∀ L : Log (NormRep u v) Payload Result n,
      Option (ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K)
        (Atom:=Atom) (Probe:=Probe) L))
    (trace : Log (NormRep u v) Payload Result n) :
    let selected := exactObservedSelector D solver
    let eligible := fun t => (selected (endpointClasses shared t)).isSome ∧
      run D (canonical ∘ endpointClasses shared t)=trace
    let wins := fun t => eligible t ∧ (actual shared selected t).isSome
    (∀ t d, actual shared selected t=some d → proper (u*v) d.val) ∧
      physicalEventMass hK eligible/2≤physicalEventMass hK wins := by
  exact adaptive_physical_success hK cop shared D
    (fun ends => (solver (run D (canonical ∘ ends))).map (fromObserved D ends))
    (fun ends => run D (canonical ∘ ends)=trace)

theorem printed_trace_half {k : ℕ}
    (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v)) (shared : Classes u v)
    (pages : ℕ) (tapes : PublicTapes u v Payload)
    (solver : ∀ L : Log (NormRep u v) Payload (Halt (u*v)) (printedRaw (u*v)),
      Option (ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K)
        (Atom:=Atom) (Probe:=Probe) L))
    (trace : Log (NormRep u v) Payload (Halt (u*v)) (printedRaw (u*v))) :
    let D := start (printedRaw (u*v)) (printedCaps (u*v) pages) tapes shared
    let selected := exactObservedSelector D solver
    let eligible := fun t => (selected (endpointClasses shared t)).isSome ∧
      recorded (printedRaw (u*v)) (printedCaps (u*v) pages) tapes shared (endpointClasses shared t)=trace
    let wins := fun t => eligible t ∧ (actual shared selected t).isSome
    (∀ t d, actual shared selected t=some d → proper (u*v) d.val) ∧
      physicalEventMass hK eligible/2≤physicalEventMass hK wins :=
  exact_trace_half hK cop shared _ solver trace

end MainPrivateObservedLedger
