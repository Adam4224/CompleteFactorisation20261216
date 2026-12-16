module

public import BitYPivotDemand
public import BitYPivotSource

@[expose] public section

/-! Joint price of demand preparation and pivot work. Each entered
cursor uses the actual retained log, before observing whether the
queue succeeds, halts, factors, or exhausts its input. -/
namespace BitYPivot
open Filter Real IntegerInputScales
open BitYBackend (Rate Cost)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm auxForm reserveQuote pivot pivotCost needed)
open BitAuxiliaryNumberSchedule (mount)
open LateAuxiliarySchedule (base charge fieldDegree)
open FifthWindowCase (mainDegree)
open NativePhysicalPrepared (Returned)
open LiteralLatePivotPhase (snapshot)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000

namespace Request
variable {k N : ℕ}

noncomputable def bill (x : Request k N) (fee : ℕ) :=
  letI := x.nz
  pivotCost x.D fee (mount k N) x.requests.length

variable (late : 15≤k)
include late

theorem pivot_rate {u : Cost (Request k)} (h : Rate 0 u) :
    Rate (base k+charge k) (fun N (x : Request k N)=>x.bill (u N x)) := by
  have cols : Rate 0 (fun N (x : Request k N)=>x.fields) :=
    Rate.bits.mono (Eventually.of_forall fun _ x=>x.fields_eq.le)
  have s := source_rate late h
  have f := h.widen s.sign
  exact (request_rate late).mul (f.add (cols.left (f.add s)))

theorem total : Rate (base k+charge k) (fun N (x : Request k N)=>
    x.cost+max (x.bill 0) (x.bill x.fee)) := by
  have prep := (price late).widen (le_add_of_nonneg_right (charge_pos late).le)
  exact prep.add ((pivot_rate late (Rate.c 0)).max (pivot_rate late (fee_rate late)))

end Request

theorem estimate {k : ℕ} (late : 15≤k) {η : ℝ} (hp : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (_out : D.Probes) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
      (a : FieldSlot N.size→ProbeNumbers)
      (_known : ∀i,a i=numbers (D.P i) (LateUniformProbeFamily.width N))
      (form : SourceForm D) (_same : ∀i,form i=auxForm D i)
      (log : Returned (Raw (k:=k) (N:=N))) (pos : 0<N)
      (bits middle : List Bool) (shared : ℕ) (obs : List (ℕ×ℕ))
      (kept : List (ℕ×PrivateWordProduct.Records)) (scalars : List (ℕ×PrivateChronological.Row N)),
    BitPrivatePaidPublic.capture D a rh grh pos bits =
      (some (shared,.returned obs kept .rows scalars),middle) →
    readSlotsWith k N kept=some log →
    let S := mount k N
    let ps := needed (k:=k) (N:=N) S log
    let work := (pivot D rh grh 0 S a form ps middle).1
    let prep := (BitPublicDemandClock.run N.size S.base (snapshot log)).2
    ((prep+max work (reserveQuote D a form log):ℕ):ℝ) ≤ exp ((base k+charge k+η)*H N) := by
  filter_upwards [(Request.total late).bound _ hp] with N h
  intro inst n m dn dm D out rh grh a known form same log pos bits middle shared obs kept scalars hit read
  let x : Request k N := ⟨n,m,dn,dm,D,out,rh,grh,a,known,form,same,log,
    ⟨pos,bits,shared,obs,kept,scalars,middle,hit,read⟩⟩
  have demand := BitPublicDemandClock.bound N.size (mount k N).base (snapshot log)
  have pivoted := BitPublicPivotDebit.pivot_bound D rh grh 0 a form x.requests middle
  exact (Nat.cast_le.mpr (Nat.add_le_add demand
    (max_le_max pivoted (show reserveQuote D a form log ≤ x.bill x.fee from le_rfl)))).trans (h x)

end BitYPivot
set_option linter.hashCommand false in
#print axioms BitYPivot.estimate
