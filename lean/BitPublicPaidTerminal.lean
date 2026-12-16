module

public import Batteries.Tactic.OpenPrivate
public import BitPublicResidentHandoff
public import BitPublicWatchdog

@[expose] public section

/-! Astra 6.2. Debit the part of the public path actually reached by the
private capture, using resident forms and the unread suffix. -/
namespace BitPublicPaidTerminal

open LateOpenedProbePayoff (Data)
open NativeMixedLedger NativeObservedArchive
open RoughReachedSetupData (ProbeNumbers)
open BitPublicFinalCursor (Receipt Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm auxForm reserveQuote)
open MainInternalChildLoop (Outcome)
open BitPublicPaidTerminal (numericalRows)

set_option maxHeartbeats 1000000
set_option maxRecDepth 26500

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))

private theorem backend_cast {r s : ℕ} (same : r=s) (A rest shared : ℕ)
    (F : Family N N.size) (log : NativePhysicalPrepared.Returned r) (pivots : PivotRows N.size)
    (scalars : List (ℕ×PrivateChronological.Row N)) (bits : List (ℕ×ZMod 2)) :
    BitPublicBackendReserve.reserve A rest ⟨cast (congrArg NativePhysicalPrepared.Returned same) log,pivots⟩
      F shared scalars bits=BitPublicBackendReserve.reserve A rest ⟨log,pivots⟩ F shared scalars bits := by
  cases same
  rfl

def resume (form : SourceForm D) (A shared left : ℕ)
    (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N)))
    (scalars : List (ℕ×PrivateChronological.Row N)) (input : List Bool) : Option (Receipt N) :=
  (sparse D out rh grh a known form A log left input).bind
    fun ((result,tail),rest) =>
      match result with
      | .failed => some ⟨none,tail,rest,A+1⟩
      | .factor d cert => some ⟨some ⟨d,cert⟩,tail,rest,A+1⟩
      | .row (F,pivots,bits) =>
        (BitPublicBackendReserve.reserve A rest ⟨numericalRows k N log,pivots⟩ F shared scalars bits).map
          (fun (factor,left) => ⟨factor,tail,left,rest-left⟩)

theorem resume_value (form : SourceForm D) (sameForm : ∀i,form i=auxForm D i)
    (ok : ∃Fs,D.auxResult=.row Fs) (A shared left : ℕ)
    (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N)))
    (scalars : List (ℕ×PrivateChronological.Row N)) (input : List Bool)
    (fit : reserveQuote D a form log≤left) :
    resume D out rh grh a known form A shared left log scalars input =
      BitPublicWatchdog.resume D out rh grh a known A shared (left-reserveQuote D a form log) log scalars input := by
  rw [resume,BitPublicWatchdog.resume,sparse_value D out rh grh a known form sameForm ok A log left input fit]
  apply congrArg (Option.bind (β:=Receipt N)
    (BitPublicSparseReserve.reservedWith D out rh grh log a known (left-reserveQuote D a form log) input))
  funext packet
  obtain ⟨⟨result,tail⟩,rest⟩ := packet
  cases result with
  | failed | factor => rfl
  | row row =>
    obtain ⟨F,pivots,bits⟩ := row
    exact congrArg (Option.map (fun x : Option (LiteralPublicFactorJoin.Factor N) × ℕ =>
      (⟨x.1,tail,x.2,rest-x.2⟩ : Receipt N)))
      (backend_cast (BitPrivateInitializedSlot.raw_eq (Nat.pos_of_ne_zero (NeZero.ne N)) k).symm
        A rest shared F log pivots scalars bits)

def earlyFee (N A : ℕ) : ReachedPublicCursor.Private N→ℕ
  | .factor _ _=>8*BitPublicModularClock.unitTicks A N
  | _=>A+1

def early {N : ℕ} (left cost : ℕ) (answer : Option (LiteralPublicFactorJoin.Factor N))
    (input : List Bool) : Option (Receipt N) :=
  if cost≤left then some ⟨answer,input,left-cost,cost⟩ else none

def finish (form : SourceForm D) (A shared left prepare : ℕ)
    (captured : ReachedPublicCursor.Private N) (input : List Bool) : Option (Receipt N) :=
  match captured with
  | .returned _ kept .rows scalars =>
    if prepare≤left then
      let rest := left-prepare
      match readSlotsWith k N kept with
      | none => some ⟨none,input,rest,prepare⟩
      | some log => resume D out rh grh a known form A shared rest log scalars input
    else none
  | .factor d _ => early left (8*BitPublicModularClock.unitTicks A N) (LiteralChronologicalBackend.verify d) input
  | .exhausted _ => early left (A+1) none input
  | .returned _ _ (.factor d) _ => early left (A+1) (some d) input
  | .returned _ _ .invalidNorm _ => early left (A+1) none input
  | .returned _ _ (.exhaustion _) _ => early left (A+1) none input

def fits (form : SourceForm D) (A left prepare : ℕ) (captured : ReachedPublicCursor.Private N)
    (input : List Bool) : Prop :=
  match captured with
  | .returned _ kept .rows _ =>
    prepare≤left ∧ ∀ log,readSlotsWith k N kept=some log→
      let pay := reserveQuote D a form log
      pay≤left-prepare ∧ BitPublicWatchdog.fits D out rh grh a known A (left-prepare-pay) captured input
  | state => earlyFee N A state≤left

theorem finish_value (form : SourceForm D) (sameForm : ∀i,form i=auxForm D i)
    (ok : ∃Fs,D.auxResult=.row Fs) (A shared left prepare : ℕ)
    (captured : ReachedPublicCursor.Private N) (input : List Bool)
    (paid : fits D out rh grh a known form A left prepare captured input) :
    (finish D out rh grh a known form A shared left prepare captured input).map Receipt.value =
      (ReachedVerifiedFactorOutput.finish (ReachedEveryProbeTable.publicReader D out rh grh) shared captured).read input := by
  cases captured with
  | factor d spent => simp only [fits,earlyFee] at paid; simp only [finish,early,if_pos paid]; rfl
  | exhausted spent => simp only [fits,earlyFee] at paid; simp only [finish,early,if_pos paid]; rfl
  | returned spent kept outcome scalars =>
    cases outcome with
    | factor d => simp only [fits,earlyFee] at paid; simp only [finish,early,if_pos paid]; rfl
    | invalidNorm => simp only [fits,earlyFee] at paid; simp only [finish,early,if_pos paid]; rfl
    | exhaustion why => simp only [fits,earlyFee] at paid; simp only [finish,early,if_pos paid]; rfl
    | rows =>
      simp only [finish,if_pos paid.1]
      cases got : readSlotsWith k N kept with
      | none =>
        have absent := (BitPublicFinalCursor.readSlotsWith_value k N kept).symm.trans got
        simp only [ReachedVerifiedFactorOutput.finish,absent]
        rfl
      | some log =>
        change (resume D out rh grh a known form A shared (left-prepare) log scalars input).map Receipt.value = _
        have budget := paid.2 log got
        let rest := left-prepare-reserveQuote D a form log
        rw [resume_value D out rh grh a known form sameForm ok A shared (left-prepare) log scalars input budget.1,
          ← BitPublicWatchdog.finish_value D out rh grh a known A shared rest
            (.returned spent kept .rows scalars) input budget.2]
        simp only [BitPublicWatchdog.finish,got]
        cases BitPublicWatchdog.resume D out rh grh a known A shared rest log scalars input <;> rfl

end BitPublicPaidTerminal

set_option linter.hashCommand false in
#print axioms BitPublicPaidTerminal.finish_value
