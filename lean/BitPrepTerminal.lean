module

public import BitPrepPivot
public import BitPublicPrepRate
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The preparation account is distinct from the pivot, solver and
reconstruction reserves. The work component survives all failed reads
and failed reservations. -/
namespace BitPrepTerminal
open BitPrepPivot (Log sparse sparse_value sparse_bound afterSlots)
open BitPrepQuote (slots slotsCap slots_value slots_bound)
open BitPublicPaidTerminal (resume finish fits)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger NativeObservedArchive
open RoughReachedSetupData (ProbeNumbers)
open BitPublicFinalCursor (Receipt Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm auxForm reserveQuote)
open MainInternalChildLoop (Outcome)
open BitPublicPaidTerminal (numericalRows)
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 4000

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
  (form : SourceForm D)

abbrev Scalars (N : ℕ) := List (ℕ×PrivateChronological.Row N)
abbrev Kept := List (ℕ×PrivateWordProduct.Records)

def deliver (k : ℕ) (A shared : ℕ) (scalars : Scalars N) (log : Log k N)
    (packet : Option ((ReachedPublicCursor.Public N N.size × List Bool) × ℕ)) : Option (Receipt N) :=
  packet.bind fun ((result,tail),rest) =>
    match result with
    | .failed => some ⟨none,tail,rest,A+1⟩
    | .factor d cert => some ⟨some ⟨d,cert⟩,tail,rest,A+1⟩
    | .row (F,pivots,payload) =>
      (BitPublicBackendReserve.reserve A rest ⟨numericalRows k N log,pivots⟩ F shared scalars payload).map
        (fun (factor,left) => ⟨factor,tail,left,rest-left⟩)

theorem next_value (A shared left : ℕ) (scalars : Scalars N) (bits : List Bool) (log : Log k N) :
    deliver k A shared scalars log (sparse D out rh grh a known form A left bits log).1 =
    resume D out rh grh a known form A shared left log scalars bits := by
  simp only [deliver,sparse_value,resume]
  apply congrArg (Option.bind (β:=Receipt N)
    (BitPublicPaidTerminal.sparse D out rh grh a known form A log left bits))
  funext hit
  obtain ⟨⟨result,tail⟩,rest⟩ := hit
  cases result <;> rfl

def dispatch {α β γ : Type} (ready : Prop) [Decidable ready] (q : Option α × ℕ)
    (onFail : β) (run : α → Option γ × ℕ) (post : α → Option γ → Option β) : Option β × ℕ :=
  if ready then
    match q.1 with
    | none => (some onFail,q.2)
    | some v => let r := run v; (post v r.1,q.2+r.2)
  else (none,0)

private theorem dispatch_value {α β γ : Type} (ready : Prop) [Decidable ready] (q : Option α × ℕ)
    (onFail : β) (run : α → Option γ × ℕ) (post : α → Option γ → Option β) (seen : Option α) (go : α → Option β)
    (reading : q.1 = seen) (same : ∀ x, post x (run x).1 = go x) :
    (dispatch ready q onFail run post).1 =
      if ready then (match seen with | none => some onFail | some v => go v) else none := by
  subst seen
  unfold dispatch
  split
  · cases q.1 with
    | none => rfl
    | some v => exact same v
  · rfl

private theorem dispatch_bound {α β γ : Type} (ready : Prop) [Decidable ready] (q : Option α × ℕ)
    (onFail : β) (run : α → Option γ × ℕ) (post : α → Option γ → Option β) (seen : Option α) (fee : ℕ) (bound : α → ℕ)
    (reading : q.1 = seen) (price : q.2 ≤ fee) (good : ∀ x, (run x).2 ≤ bound x) :
    (dispatch ready q onFail run post).2 ≤ fee + (seen.map bound).getD 0 := by
  subst seen
  unfold dispatch
  split
  · cases q.1 with
    | none => exact price.trans (Nat.le_add_right _ _)
    | some v => exact Nat.add_le_add price (good v)
  · exact Nat.zero_le _

def rows (A shared left prepare : ℕ) (kept : Kept) (scalars : Scalars N) (bits : List Bool) :
    Option (Receipt N) × ℕ :=
  dispatch (α:=Log k N) (prepare ≤ left) (slots k N kept) ⟨none,bits,left-prepare,prepare⟩
    (sparse D out rh grh a known form A (left-prepare) bits)
    (deliver k A shared scalars)

def envelope (A left prepare : ℕ) (kept : Kept) (bits : List Bool) : ℕ :=
  slotsCap k N kept+
    (@Option.map (Log k N) ℕ
      (afterSlots D out rh grh a known form A (left-prepare) bits) (readSlotsWith k N kept)).getD 0

theorem read_log (k N : ℕ) [NeZero N] (kept : Kept) :
    @Eq (Option (Log k N)) (slots k N kept).1 (readSlotsWith k N kept) := slots_value k N kept

theorem rows_bound (A shared left prepare : ℕ) (kept : Kept) (scalars : Scalars N) (bits : List Bool) :
    (rows D out rh grh a known form A shared left prepare kept scalars bits).2 ≤
    envelope D out rh grh a known form A left prepare kept bits :=
  dispatch_bound (α:=Log k N) (prepare ≤ left) (slots k N kept)
    (⟨none,bits,left-prepare,prepare⟩ : Receipt N)
    (sparse D out rh grh a known form A (left-prepare) bits)
    (deliver k A shared scalars)
    (readSlotsWith k N kept) (slotsCap k N kept)
    (afterSlots D out rh grh a known form A (left-prepare) bits)
    (read_log k N kept) (slots_bound k N kept)
    (sparse_bound D out rh grh a known form A (left-prepare) bits)

theorem rows_value (A shared left prepare : ℕ) (spent : List (ℕ×ℕ)) (kept : Kept)
    (scalars : Scalars N) (bits : List Bool) :
    (rows D out rh grh a known form A shared left prepare kept scalars bits).1 =
    finish D out rh grh a known form A shared left prepare (.returned spent kept .rows scalars) bits := by
  unfold rows
  refine (dispatch_value (α:=Log k N) (prepare ≤ left) (slots k N kept)
    (⟨none,bits,left-prepare,prepare⟩ : Receipt N)
    (sparse D out rh grh a known form A (left-prepare) bits)
    (deliver k A shared scalars)
    (readSlotsWith k N kept) (fun log =>
    resume D out rh grh a known form A shared (left-prepare) log scalars bits)
    (read_log k N kept) (next_value D out rh grh a known form A shared (left-prepare) scalars bits)).trans ?_
  by_cases h : prepare ≤ left
  · simp only [finish,ite_eq_left h]
    cases got : readSlotsWith k N kept <;> rfl
  · simp only [finish,ite_eq_right h]

end BitPrepTerminal
