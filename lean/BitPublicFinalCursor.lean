module

public import BitPublicSparseReserve
public import BitPublicFinalClock

@[expose] public section

/-! Astra 6.2. The single reached terminal consumes the retained archive
and the original scalar chronology. Its sparse debit and deterministic
backend receipt are distinct from the auxiliary pivot work. -/
noncomputable section
namespace BitPublicFinalCursor

open NativeMixedLedger NativeObservedArchive
open MainInternalChildLoop (Outcome)
open LiteralPublicFactorJoin (Factor)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)

set_option maxHeartbeats 7200000
set_option maxRecDepth 25000

structure Receipt (N : ℕ) where
  factor : Option (Factor N)
  tail : List Bool
  remaining : ℕ
  backend : ℕ

def Receipt.value {N : ℕ} (r : Receipt N) : Option (Factor N)×List Bool := (r.factor,r.tail)

section Actual
variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
  (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))

abbrev Raw := LatePrivateCutoffs.raw k N

def readSlotsWith (k N : ℕ) [NeZero N] (kept : List (ℕ×PrivateWordProduct.Records)) :
    Option (NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N))) :=
  (LiteralReachedArchive.readSlots (raw:=BitPrivateInitializedSlot.raw k N) kept).map
    (cast (congrArg NativePhysicalPrepared.Returned
      (BitPrivateInitializedSlot.raw_eq (Nat.pos_of_ne_zero (NeZero.ne N)) k)))

private theorem readSlots_cast {r s : ℕ} (h : r=s) (kept : List (ℕ×PrivateWordProduct.Records)) :
    (LiteralReachedArchive.readSlots (raw:=r) kept).map
      (cast (congrArg NativePhysicalPrepared.Returned h))=LiteralReachedArchive.readSlots (raw:=s) kept := by
  cases h
  cases LiteralReachedArchive.readSlots (raw:=r) kept <;> rfl

theorem readSlotsWith_value (k N : ℕ) [NeZero N] (kept : List (ℕ×PrivateWordProduct.Records)) :
    readSlotsWith k N kept=LiteralReachedArchive.readSlots (raw:=Raw (k:=k) (N:=N)) kept :=
  readSlots_cast (BitPrivateInitializedSlot.raw_eq (Nat.pos_of_ne_zero (NeZero.ne N)) k) kept

def continued (A shared left : ℕ) (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N)))
    (scalars : List (ℕ×PrivateChronological.Row N)) (input : List Bool) : Option (Receipt N) :=
  (BitPublicSparseReserve.reservedWith D out rh grh log a known left input).map
    fun ((result,tail),rest) =>
      match result with
      | .factor d cert => ⟨some ⟨d,cert⟩,tail,rest,A+1⟩
      | .failed => ⟨none,tail,rest,A+1⟩
      | .row (F,pivots,bits) =>
        let checked := BitPublicFinalClock.finish A ⟨log,pivots⟩ F shared scalars bits
        ⟨checked.1,tail,rest,checked.2⟩

def enough (left : ℕ) (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N)))
    (input : List Bool) : Prop :=
  let p := BitPublicSparseReserve.preparedWith D out rh grh log a known
  ∀ pivot tail,p.2 input=some (pivot,tail)→
    BitPublicSparseReserve.fits p.1 (BitPublicSparseReserve.pack D) log
      (BitPublicSparseReserve.markWidthWith k N n m a) left pivot

theorem continued_value (A shared left : ℕ) (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N)))
    (scalars : List (ℕ×PrivateChronological.Row N)) (input : List Bool)
    (budget : enough D out rh grh a known left log input) :
    (continued D out rh grh a known A shared left log scalars input).map Receipt.value=
      ((ReachedEveryProbeTable.publicReader D out rh grh log).read input).map
        (fun (p,tail) => (match p with
          | .factor d h => some ⟨d,h⟩
          | .failed => none
          | .row (F,pivots,bits) => LiteralCompletedBackend.continuePayload ⟨log,pivots⟩ F shared scalars bits,tail)) := by
  rw [←BitPublicSparseReserve.reservedWith_value D out rh grh log a known left input budget]
  unfold continued
  cases BitPublicSparseReserve.reservedWith D out rh grh log a known left input with
  | none => rfl
  | some r =>
    obtain ⟨⟨p,tail⟩,rest⟩ := r
    cases p with
    | failed => rfl
    | factor d hd => rfl
    | row packed =>
      obtain ⟨F,pivots,bits⟩ := packed
      simp only [Option.map_some,Receipt.value,BitPublicFinalClock.finish_value]

def finish (A shared left : ℕ) (captured : ReachedPublicCursor.Private N)
    (input : List Bool) : Option (Receipt N) :=
  match captured with
  | .factor d _ =>
    some ⟨LiteralChronologicalBackend.verify d,input,left,8*BitPublicModularClock.unitTicks A N⟩
  | .exhausted _ => some ⟨none,input,left,A+1⟩
  | .returned _ kept result scalars =>
    match result with
    | .factor d => some ⟨some d,input,left,A+1⟩
    | .exhaustion _ | .invalidNorm => some ⟨none,input,left,A+1⟩
    | .rows =>
      match readSlotsWith k N kept with
      | none => some ⟨none,input,left,(kept.length+1)*(A+1)⟩
      | some log => (continued D out rh grh a known A shared left log scalars input).map
        (fun checked=>{ checked with backend := checked.backend+(kept.length+1)*(A+1) })

def fits (left : ℕ) (captured : ReachedPublicCursor.Private N) (input : List Bool) : Prop :=
  match captured with
  | .returned _ kept .rows _ =>
    ∀ log,LiteralReachedArchive.readSlots (raw:=Raw (k:=k) (N:=N)) kept=some log→
      enough D out rh grh a known left log input
  | _ => True

theorem finish_value (A shared left : ℕ) (captured : ReachedPublicCursor.Private N)
    (input : List Bool) (paid : fits D out rh grh a known left captured input) :
    (finish D out rh grh a known A shared left captured input).map Receipt.value =
      (ReachedVerifiedFactorOutput.finish (ReachedEveryProbeTable.publicReader D out rh grh) shared captured).read input := by
  cases captured with
  | factor d used => rfl
  | exhausted used => rfl
  | returned spent kept result scalars =>
    cases result with
    | factor d => rfl
    | invalidNorm => rfl
    | exhaustion why => rfl
    | rows =>
      cases mounted : LiteralReachedArchive.readSlots (raw:=Raw (k:=k) (N:=N)) kept with
      | none => simp only [finish,readSlotsWith_value,ReachedVerifiedFactorOutput.finish,mounted]; rfl
      | some log =>
        have budget := paid log mounted
        have noChange (r : Option (Receipt N)) :
            (r.map (fun x=>{ x with backend := x.backend+(kept.length+1)*(A+1) })).map Receipt.value=
              r.map Receipt.value := by cases r <;> rfl
        simp only [finish,readSlotsWith_value,mounted,noChange,continued_value D out rh grh a known A shared left log scalars input budget,
          ReachedVerifiedFactorOutput.finish,SmallFactorStreamedTrials.read_bind,SmallFactorStreamedTrials.transform,
          SmallFactorStreamedTrials.thenRead]
        cases (ReachedEveryProbeTable.publicReader D out rh grh log).read input with
        | none => rfl
        | some res => obtain ⟨reply,tail⟩ := res; cases reply <;> rfl

end Actual
end BitPublicFinalCursor

set_option linter.hashCommand false in
#print axioms BitPublicFinalCursor.finish_value
