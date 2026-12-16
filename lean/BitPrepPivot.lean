module

public import BitPrepQuote
public import BitPrepMatrix
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The pivot reader and the independent cost meter each get a
quotation allowance. Both passes are charged on a refused reserve. -/
namespace BitPrepPivot
open BitPublicPivotDebit (unitFee pivot reserve)
open BitAuxiliaryNumberSchedule (mount)
open BitPublicPivotCursor (draws memo memo_value)
open BitPrepQuote
open LateOpenedProbePayoff (Data)
open NativeMixedLedger NativeObservedArchive
open RoughReachedSetupData (ProbeNumbers)
open BitPublicFinalCursor (Receipt Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm auxForm reserveQuote)
open MainInternalChildLoop (Outcome)
open BitPublicPaidTerminal (numericalRows)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8000

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
  (form : SourceForm D)

abbrev Log (k N : ℕ) := NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)

def follow {α β : Type} (q : Option α) (work : ℕ) (f : α → Option β × ℕ) :
    Option β × ℕ :=
  match q with
  | none => (none,work)
  | some v => let r := f v; (r.1,work+r.2)

theorem follow_value {α β : Type} (q : Option α) (work : ℕ) (f : α → Option β × ℕ)
    (g : α → Option β) (same : ∀ x, (f x).1 = g x) :
    (follow q work f).1 = q.bind g := by
  cases q with
  | none => rfl
  | some x => exact same x

theorem follow_bound {α β : Type} (q : Option α) (work : ℕ) (f : α → Option β × ℕ)
    (w : ℕ) (g : α → ℕ) (up : work ≤ w) (fit : ∀ x, (f x).2 ≤ g x) :
    (follow q work f).2 ≤ w+(q.map g).getD 0 := by
  cases q with
  | none => exact up.trans (Nat.le_add_right _ _)
  | some x => exact Nat.add_le_add up (fit x)

def sparse (A left : ℕ) (bits : List Bool) (rows : Log k N) :
    Option ((ReachedPublicCursor.Public N N.size×List Bool)×ℕ) × ℕ :=
  follow (reserve D rh grh a form rows left bits) (2*(quote D a form rows).2)
    fun u => BitPrepMatrix.solve A (BitPublicPaidTerminal.family D out a known)
      (BitPublicSparseReserve.pack D) (numericalRows k N rows)
      (BitPublicSparseReserve.markWidthWith k N n m a) u.2 u.1.1 u.1.2

theorem sparse_value (A left : ℕ) (bits : List Bool) (rows : Log k N) :
    (sparse D out rh grh a known form A left bits rows).1 =
      BitPublicPaidTerminal.sparse D out rh grh a known form A rows left bits := by
  unfold sparse BitPublicPaidTerminal.sparse
  apply follow_value
  rintro ⟨⟨p,tail⟩,rest⟩
  exact BitPrepMatrix.value A (BitPublicPaidTerminal.family D out a known)
    (BitPublicSparseReserve.pack D) (numericalRows k N rows)
    (BitPublicSparseReserve.markWidthWith k N n m a) rest p tail

def afterSlots (A left : ℕ) (bits : List Bool) (rows : Log k N) : ℕ :=
  2*quoteCap D a form rows+
    ((reserve D rh grh a form rows left bits).map fun u =>
      BitPrepMatrix.ceiling A (BitPublicPaidTerminal.family D out a known)
        (BitPublicSparseReserve.pack D) (numericalRows k N rows) u.1.1).getD 0

theorem sparse_bound (A left : ℕ) (bits : List Bool) (rows : Log k N) :
    (sparse D out rh grh a known form A left bits rows).2 ≤
      afterSlots D out rh grh a known form A left bits rows := by
  unfold sparse afterSlots
  apply follow_bound
  · exact Nat.mul_le_mul_left 2 (quote_bound D a form rows)
  · intro u
    exact BitPrepMatrix.bound A (BitPublicPaidTerminal.family D out a known)
      (BitPublicSparseReserve.pack D) (numericalRows k N rows)
      (BitPublicSparseReserve.markWidthWith k N n m a) u.2 u.1.1 u.1.2

end BitPrepPivot
