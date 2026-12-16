module

public import BitPublicBackendReserve
public import BitPublicFinalCursor

@[expose] public section

/-! Astra 6.2. The reached public terminal reserves the sparse kernel
and deterministic reconstruction in execution order. -/
noncomputable section
namespace BitPublicWatchdog

open NativeMixedLedger NativeObservedArchive
open MainInternalChildLoop (Outcome)
open LiteralPublicFactorJoin (Factor)
open BitPublicFinalCursor (Raw Receipt readSlotsWith)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)

set_option maxHeartbeats 8800000
set_option maxRecDepth 24000

section Actual
variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))

def resume (A shared left : ℕ) (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N)))
    (scalars : List (ℕ×PrivateChronological.Row N)) (input : List Bool) : Option (Receipt N) :=
  (BitPublicSparseReserve.reservedWith D out rh grh log a known left input).bind
    fun ((result,tail),rest) =>
      match result with
      | .failed => some ⟨none,tail,rest,A+1⟩
      | .factor d cert => some ⟨some ⟨d,cert⟩,tail,rest,A+1⟩
      | .row (F,pivots,bits) =>
        (BitPublicBackendReserve.reserve A rest ⟨log,pivots⟩ F shared scalars bits).map
          (fun (factor,left) => ⟨factor,tail,left,rest-left⟩)

def backendFits (A left : ℕ) (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N)))
    (scalars : List (ℕ×PrivateChronological.Row N)) (input : List Bool) : Prop :=
  ∀ F pivots b tail rest,
    BitPublicSparseReserve.reservedWith D out rh grh log a known left input=some ((.row (F,pivots,b),tail),rest) →
      BitPublicBackendReserve.budget A ⟨log,pivots⟩ F scalars b≤rest

theorem continue_value (A shared left : ℕ) (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N)))
    (scalars : List (ℕ×PrivateChronological.Row N)) (input : List Bool)
    (h : backendFits D out rh grh a known A left log scalars input) :
    (resume D out rh grh a known A shared left log scalars input).map Receipt.value=
      (BitPublicFinalCursor.continued D out rh grh a known A shared left log scalars input).map Receipt.value := by
  unfold resume BitPublicFinalCursor.continued
  cases got : BitPublicSparseReserve.reservedWith D out rh grh log a known left input with
  | none => rfl
  | some result =>
    obtain ⟨⟨reply,tail⟩,rest⟩ := result
    cases reply with
    | failed => rfl
    | factor d proper => rfl
    | row data =>
      obtain ⟨F,pivots,b⟩ := data
      have budget := h F pivots b tail rest got
      change ((BitPublicBackendReserve.reserve A rest ⟨log,pivots⟩ F shared scalars b).map
        (fun (factor,left) => (⟨factor,tail,left,rest-left⟩ : Receipt N))).map Receipt.value =
        some ((BitPublicFinalClock.finish A ⟨log,pivots⟩ F shared scalars b).1,tail)
      rw [BitPublicBackendReserve.reserve_value A rest ⟨log,pivots⟩ F shared scalars b budget,
        BitPublicFinalClock.finish_value]
      rfl

def finish (A shared left : ℕ) (captured : ReachedPublicCursor.Private N)
    (input : List Bool) : Option (Receipt N) :=
  match captured with
  | .returned _ kept .rows scalars =>
    match readSlotsWith k N kept with
    | none => some ⟨none,input,left,(kept.length+1)*(A+1)⟩
    | some log => (resume D out rh grh a known A shared left log scalars input).map
      (fun checked=>{checked with backend := checked.backend+(kept.length+1)*(A+1)})
  | state => BitPublicFinalCursor.finish D out rh grh a known A shared left state input

def fits (A left : ℕ) (captured : ReachedPublicCursor.Private N) (input : List Bool) : Prop :=
  BitPublicFinalCursor.fits D out rh grh a known left captured input ∧
  match captured with
  | .returned _ kept .rows scalars =>
    ∀ log,readSlotsWith k N kept=some log→backendFits D out rh grh a known A left log scalars input
  | _ => True

theorem finish_value (A shared left : ℕ) (captured : ReachedPublicCursor.Private N)
    (input : List Bool) (paid : fits D out rh grh a known A left captured input) :
    (finish D out rh grh a known A shared left captured input).map Receipt.value=
      (ReachedVerifiedFactorOutput.finish (ReachedEveryProbeTable.publicReader D out rh grh) shared captured).read input := by
  rw [←BitPublicFinalCursor.finish_value D out rh grh a known A shared left captured input paid.1]
  cases captured with
  | factor d used => rfl
  | exhausted used => rfl
  | returned spent kept result scalars =>
    cases result with
    | factor d => rfl
    | invalidNorm => rfl
    | exhaustion why => rfl
    | rows =>
      cases got : readSlotsWith k N kept with
      | none => simp only [finish,BitPublicFinalCursor.finish,got]
      | some log =>
        have frozen (r : Option (Receipt N)) :
            (r.map (fun x=>{x with backend := x.backend+(kept.length+1)*(A+1)})).map Receipt.value=
              r.map Receipt.value := by cases r <;> rfl
        simp only [finish,BitPublicFinalCursor.finish,got,frozen]
        exact continue_value D out rh grh a known A shared left log scalars input (paid.2 log got)

end Actual
end BitPublicWatchdog

set_option linter.hashCommand false in
#print axioms BitPublicWatchdog.finish_value
