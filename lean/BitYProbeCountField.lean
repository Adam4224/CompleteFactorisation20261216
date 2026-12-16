module

public import BitYProbeCountRaw
public import BitYProbeCountBill
public import BitYProbeCountRepeat
public import BitXCodeZMod

@[expose] public section

/-! The source field computation with a metered report closure.
The reader, tape access, fee arithmetic, retry and sequence drivers are
all executed by the same tree evaluator. -/
namespace BitYProbeCount
open BitXCode BitYCost BitProbePaidLoops
open NativeInitializedField (Proposal)
open NativeLiteralPrimeTest (test)
open NativeProbeIdealField (Population Tuple)
open NativeProbeLiteralField (Raw)
open RoughReachedSetupData (ProbeNumbers)
open BitIntegerProbeCursor (Exact)
open BitProbePaidCursor (report field packet proposalCap report_bound)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

abbrev RPopulation {N n : ℕ} (P : Proposal N n) (w : ℕ) : Rel (Population P w) :=
  RS (fun obj : SignedCertificates.Probe P.f =>
    more (RN obj.p) (more (Erased _ obj.prime) (more (RZ obj.p obj.r)
      (more (Erased _ obj.root) (fun _ => True)))))
    (fun z => z ∈ NativeProbeInitializedTuple.pop P w)

abbrev RNumbers : Rel ProbeNumbers := fun a =>
  more (RI a.bad) (more (RN a.discriminant) (more (RN a.height)
    (more (RN a.precision) (more (RN a.count) (more (RN a.cap) (fun _ => True))))))

abbrev Correct := ∀ p,test p=true ↔ p.Prime

abbrev RReport := Arrow RN fun {N} => Arrow RN fun {n} => Arrow (RProposal N n) fun P =>
  Arrow RN fun w => Arrow (Erased Correct) fun _ => Arrow RN fun _ =>
  Arrow (Arrow (RF (n+2+1)) (fun _ => RI)) fun F => Arrow (Erased (F=P.form)) fun _ =>
  Arrow RN fun t => Arrow (Erased (t=NativeProbeParameters.precision P w)) fun _ =>
  Arrow (RRaw P w) fun _ => RP (RO (RPopulation P w)) RN

abbrev RField := Arrow RN fun {N} => Arrow RN fun {n} => Arrow (RProposal N n) fun P =>
  Arrow RN fun w => Arrow (Erased Correct) fun _ => Arrow RN fun _ =>
  Arrow (Arrow (RF (n+2+1)) (fun _ => RI)) fun F => Arrow (Erased (F=P.form)) fun _ =>
  Arrow RNumbers fun a => Arrow (Erased (Exact P w a)) fun _ =>
  Arrow (RL RB) fun _ => RRun (Arrow (RF (NativeProbeIdealField.count P)) fun _ => RPopulation P w)

variable {N n : ℕ} (P : Proposal N n) (w : ℕ) (correct : Correct) (A : ℕ)
  (F : FieldIncidences.Form (n+2)) (same : F=P.form)
  (a : ProbeNumbers) (ok : Exact P w a)

abbrev RRep := Arrow (RRaw P w) (fun _ => RP (RO (RPopulation P w)) RN)

theorem transport {α : Type} {m k : ℕ} (Q : Rel α) (e : m=k) (r : Run (Fin m → α))
    {z : T} (h : RRun (Arrow (RF m) (fun _ => Q)) r z) :
    RRun (Arrow (RF k) (fun _ => Q))
      (r.1.map (fun (o,tail) =>
        (o.map (fun f i => f ⟨i.val,by rw [e]; exact i.isLt⟩),tail)),r.2) z := by
  subst k
  rcases r with ⟨_|⟨_|f,tail⟩,c⟩ <;> exact h

theorem word_rule (p z : T) :
    Arrow (RL RB) (fun _ => RO (RP (RRaw P w) (RL RB)))
      (BitProbePackedReader.raw P w a.precision ok.precision) (rawClosure N n p w a.precision z) := by
  intro bits t ht
  rw [input_eq ht]
  obtain ⟨v,hv,rv⟩ := raw_call P w a.precision ok.precision bits p z
  exact ⟨v,hv.value,rv.value⟩

theorem field_run (p z c : T) (bits : List Bool) (r : T)
    (hr : RRep P w (report P w correct A F same a.precision ok.precision) r) :
    Realizes (RRun (Arrow (RF (NativeProbeIdealField.count P)) (fun _ => RPopulation P w)))
      (field P w correct A F same a ok bits)
      repeatBody (repeatFrame a.count bits a.cap (rawClosure N n p w a.precision z)
        (packet A N (n+2) a.precision) r c) := by
  obtain ⟨v,hv,rv⟩ := repeat_realizes (word_rule P w a ok p z) hr
    (report_bound P w correct A F same a.precision ok.precision)
    a.count a.cap (packet A N (n+2) a.precision) bits c
  exact ⟨v,hv,transport _ ok.count _ rv⟩

def ReportCalls (r : T) (K : ℕ) :=
  ∀ (t : Raw P w) (u : T), TapeCalls t u (rawFee N n a.precision) →
    ∃ y, Call r u y K ∧ RP (RO (RPopulation P w)) RN
      (report P w correct A F same a.precision ok.precision t) y

theorem trial (p z r : T) (K : ℕ) (hr : ReportCalls P w correct A F same a ok r K)
    (bits : List Bool) : Trial (RPopulation P w)
      (BitProbePackedReader.raw P w a.precision ok.precision)
      (report P w correct A F same a.precision ok.precision)
      (rawClosure N n p w a.precision z) r (rawFee N n a.precision+K) bits := by
  obtain ⟨v,hv,rv⟩ := raw_call P w a.precision ok.precision bits p z
  refine ⟨v,hv.mono (by omega),?_⟩
  rcases h : BitProbePackedReader.raw P w a.precision ok.precision bits with _ | ⟨t,tail⟩ <;>
    rw [h] at rv
  · exact rv
  obtain ⟨u,rfl,hu⟩ := rv
  obtain ⟨_,hy,o,_,rfl,ho,rfl⟩ := hr t u hu
  exact ⟨u,o,rfl,hy.mono (by omega),ho⟩

noncomputable def blockPrice (N n A : ℕ) (F : FieldIncidences.Form (n+2)) (a : ProbeNumbers)
    (K : ℕ) :=
  repeatPrice a.count a.cap (packet A N (n+2) a.precision)
    (rawFee N n a.precision+K) (proposalCap A N F a.precision)

theorem field_count (p z c : T) (bits : List Bool) (r : T) (K : ℕ)
    (hr : ReportCalls P w correct A F same a ok r K) :
    ∃ v, Within repeatBody (repeatFrame a.count bits a.cap (rawClosure N n p w a.precision z)
        (packet A N (n+2) a.precision) r c) v (blockPrice N n A F a K) ∧
      RRun (Arrow (RF (NativeProbeIdealField.count P)) (fun _ => RPopulation P w))
        (field P w correct A F same a ok bits) v := by
  obtain ⟨v,hv,rv⟩ := repeat_count (trial P w correct A F same a ok p z r K hr)
    (report_bound P w correct A F same a.precision ok.precision)
    a.count a.cap (packet A N (n+2) a.precision) bits c
  refine ⟨v,hv,transport _ ok.count _ ?_⟩
  obtain ⟨x,y,rfl,hx,hy⟩ := rv
  refine ⟨_,_,rfl,?_,hy⟩
  generalize (seq _ _ _).1 = o at hx ⊢
  rcases o with _ | ⟨_ | f,t⟩
  · exact hx
  · obtain ⟨_,rfl,_,_,rfl,h1,h2⟩ := hx
    exact ⟨_,rfl,_,_,rfl,h1,h2⟩
  obtain ⟨_,rfl,_,_,rfl,⟨_,rfl,h1⟩,h2⟩ := hx
  exact ⟨_,rfl,_,_,rfl,⟨_,rfl,h1.value⟩,h2⟩

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.field_count
