module

public import BitYLastKernel
public import BitYSlotInduction
public import BitYSlotDraw

@[expose] public section

/-! Mount the delayed-slot induction at the actual private call.
The sampler estimate is reused on every suffix without resetting it. -/
namespace BitYLast.Private
open BitXCode BitYCost BitYResume BitYBackend Filter
open BitXCode (index)
open BitYSparseCode (idx push)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
open BitYSlotControl (SlotPlan charge)
open BitYPrivate (pairCodeTree)
open PrivateCanonicalProduct (PairCode)
open KalaiClassLaw (Reduced)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 9300000
variable {k N A P K : ℕ} (q : Request k N)

noncomputable def whereSlot (x u w : T) (a : Reduced N) :=
  push .nil slots (place q x (policy q) u w a)

noncomputable def rowLimit := (BitPrivateInitializedSlot.caps k N (geometry q).columns).rows

noncomputable def screener (x : T) := T.pair screen (opened q x (policy q))

def PaidDraw (x : T) (D : ℕ) :=
  ∀ w : List Bool, ∃ z, Call x (.bits w) z D ∧
    BitYClassRetry.Result (KalaiBinaryClassCursor.accepted q.rh q.grh N (drawLimits N (raw k N)) w) z

def OneStep (A P : ℕ) :=
  ∀ x i, Within draw (loaded q) x i → ∀ D, PaidDraw q x D →
    ∀ a u t l, KalaiBinaryClassCursor.accepted q.rh q.grh N (drawLimits N (raw k N)) q.bits =
      (some a,t) → Represents a u → Call x (.bits q.bits) (.pair (.pair u .nil) (.bits t)) l →
      a.a.gcd N=1 →
      SlotPlan (whereSlot q x u (.bits t) a) x (screener q x) (policy q)
        (pairCodeTree (PairCode.ofAccepted a)) (raw k N) (rowLimit q) (.bits t) (A+D) P

def bill (A P : ℕ) :=
  charge (rowLimit q) (raw k N).size A (raw k N) P + 15*(raw k N).size + 450

theorem loop (h : Roots q K) (s : OneStep q A P) :
    Loop q (bill q (A+drawPrice k N K) P) := by
  intro x i d a u t l hit rep c cop
  let r := whereSlot q x u (.bits t) a
  have go := s x i d _ (redraw q h d) a u t l hit rep c cop
  have init := BitYSlotControl.entered (a:=policy q) (R:=rowLimit q) rfl go
  exact BitYSlotControl.paid (idx 8 x (env:=r) rfl) (idx 7 (screener q x) (env:=r) rfl)
    (idx 6 (policy q) (env:=r) rfl) (idx 1 (pairCodeTree (PairCode.ofAccepted a)) (env:=r) rfl)
    (idx 5 (num (raw k N)) (env:=r) rfl) (idx 3 (.pair (.pair u .nil) (.bits t)) (env:=r) rfl) init

end
end BitYLast.Private
#print axioms BitYLast.Private.loop
