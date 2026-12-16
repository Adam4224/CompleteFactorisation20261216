module

public import PrivateAddressedArray
public import LatePrivateReports

@[expose] public section

/-! Astra 6.2. Each reached private norm uses its slot's five late reports.
Only the source coins indexed by that norm and report are read. The reply
contains a verified proper divisor or records whose unit and product checks passed. -/
noncomputable section
namespace LateAddressedSlots
open Finset MainPrivateScreenReports MainPrivateScreenScan MainPrivateScreenRepresented
open MainPrivateStoppedDriver MainPrivateQuotaRun MainPrivateEpochSuccess
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow
open PrivateWordProduct (Records)
open PrivateAddressedSlots (BoundedNorm endpointKey canonicalBounded)
open MainInternalChildLoop (Outcome)
open scoped Classical BigOperators
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3400000

structure Source (N : ℕ) where
  Q : ℕ
  r : ℕ
  Coins : SmallPart.Factors → Type
  finite : ∀ fs, Fintype (Coins fs)
  live : ∀ fs, Nonempty (Coins fs)
  run : ∀ fs, Coins fs → Outcome N Records

attribute [instance] Source.finite Source.live
abbrev Screen := LatePrivateReports.Table
variable {k N : ℕ}

def endState (k : ℕ) {N : ℕ} (a : BoundedNorm N) (t : Screen k N) : State a.val.val :=
  along (LatePrivateReports.reports k N t) printedOrder (initial a.val.val a.property)

abbrev SourceBook (k : ℕ) {N : ℕ} (X : Source N) :=
  (key : BoundedNorm N × Screen k N) → X.Coins (endState k key.1 key.2).factors

instance sourceBookNonempty (k : ℕ) {N : ℕ} (X : Source N) : Nonempty (SourceBook k X) :=
  ⟨fun key => Classical.choice (X.live (endState k key.1 key.2).factors)⟩

abbrev SlotBook (k : ℕ) {N : ℕ} (X : Source N) := Screen k N × SourceBook k X
abbrev ArrayBook (k : ℕ) {N : ℕ} (X : Source N) (raw : ℕ) := Fin raw → SlotBook k X

def fetch {raw : ℕ} {X : Source N} (book : ArrayBook k X raw) (i : ℕ) : SlotBook k X :=
  if hi : i<raw then book ⟨i,hi⟩ else Classical.choice (inferInstance : Nonempty (SlotBook k X))

theorem fetch_known {raw : ℕ} {X : Source N} (book : ArrayBook k X raw) (i : Fin raw) :
    fetch book i.val = book i := by simp only [fetch,dif_pos i.isLt]

def listResult (X : Source N) (a : BoundedNorm N) (b : SlotBook k X) : Outcome N Records :=
  X.run (endState k a b.1).factors (b.2 (a,b.1))

def checkedReply (X : Source N) (a : BoundedNorm N) (b : SlotBook k X) :
    DescentReply N Records :=
  match listResult X a b with
  | .failed => .discarded
  | .factor d proper => .factor ⟨d,proper⟩
  | .row ws =>
    if PrivateCheckedPhysicalRow.defect N X.Q X.r a.val.val (endState k a b.1).factors (.row ws) then
      .discarded else .completed ws

theorem checked_usable (X : Source N) (a : BoundedNorm N) (b : SlotBook k X) :
    usable (checkedReply X a b) ↔
      ¬PrivateCheckedPhysicalRow.defect N X.Q X.r a.val.val (endState k a b.1).factors (listResult X a b) := by
  unfold checkedReply
  cases listResult X a b with
  | failed => simp [usable,PrivateCheckedPhysicalRow.defect]
  | factor d good => simp [usable,PrivateCheckedPhysicalRow.defect]
  | row ws =>
    by_cases h : PrivateCheckedPhysicalRow.defect N X.Q X.r a.val.val (endState k a b.1).factors (.row ws)
    · simp [if_pos h,usable,h]
    · simp [if_neg h,usable,h]

def adverse (X : Source N) (a : BoundedNorm N) (b : SlotBook k X) : Prop :=
  ¬safeAlong (LatePrivateReports.reports k N b.1) printedOrder (initial a.val.val a.property) ∨
    (launchable N (endState k a b.1) ∧
      PrivateCheckedPhysicalRow.defect N X.Q X.r a.val.val (endState k a b.1).factors (listResult X a b))

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

def tapes {raw : ℕ} (X : Source (u*v)) (book : ArrayBook k X raw) : PublicTapes u v Records where
  reports history _ := LatePrivateReports.reports k (u*v) (fetch book history.length).1
  descend history endp actual _ :=
    if h : 0<endp.norm ∧ endp.norm≤u*v then
      let a : BoundedNorm (u*v) := ⟨⟨endp.norm,Nat.lt_succ_of_le h.2⟩,h.1⟩
      let b := fetch book history.length
      if actual.factors=(endState k a b.1).factors then checkedReply X a b else .discarded
    else .discarded

theorem state_eq {raw : ℕ} (X : Source (u*v)) (book : ArrayBook k X raw)
    (history : List (NormRep u v)) (c : Classes u v) :
    executedState (tapes X book) history c = endState k (endpointKey c) (fetch book history.length).1 := rfl

theorem descend_at {raw : ℕ} (X : Source (u*v)) (book : ArrayBook k X raw)
    (history : List (NormRep u v)) (c : Classes u v)
    (cert : launchable (u*v) (executedState (tapes X book) history c)) :
    (tapes X book).descend history (canonical c) (executedState (tapes X book) history c) cert =
      checkedReply X (endpointKey c) (fetch book history.length) := by
  dsimp only [tapes]
  rw [dif_pos ⟨canonicalPositive c,canonicalBounded c⟩]
  change (if (executedState (tapes X book) history c).factors =
      (endState k (endpointKey c) (fetch book history.length).1).factors then
        checkedReply X (endpointKey c) (fetch book history.length) else .discarded) = _
  rw [state_eq X book history c,if_pos rfl]

theorem slot_good {raw : ℕ} (X : Source (u*v)) (book : ArrayBook k X raw)
    (history : List (NormRep u v)) (c : Classes u v) (clean : CleanNorm (u*v) (canonical c).norm)
    (good : ¬adverse X (endpointKey c) (fetch book history.length)) :
    GoodSlot (tapes X book) history c := by
  constructor
  · exact clean
  · exact Classical.byContradiction (fun e => good (Or.inl e))
  · intro cert
    rw [descend_at]
    apply (checked_usable _ _ _).mpr
    intro miss
    exact good (Or.inr ⟨state_eq X book history c ▸ cert,miss⟩)

theorem good_from_length {n : ℕ} (X : Source (u*v)) {raw : ℕ} (book : ArrayBook k X raw)
    (p : Classes u v→Prop) (data : Fin n→Classes u v) (history : List (NormRep u v))
    (localGood : ∀ (i : Fin n) (h : List (NormRep u v)),h.length=history.length+i.val →
      p (data i) → GoodSlot (tapes X book) h (data i)) :
    GoodTape (tapes X book) p data history := by
  induction n generalizing history with
  | zero => with_unfolding_all exact True.intro
  | succ n ih =>
    rw [goodTape_succ]
    constructor
    · exact localGood 0 history (by simp)
    · apply ih
      intro i h len
      apply localGood i.succ h
      simp only [List.length_cons,Fin.val_succ] at len ⊢
      omega

def addressBad {raw : ℕ} (X : Source (u*v)) (S : Finset (Reduced (u*v)))
    (endpoints : Fin raw→Classes u v) (book : ArrayBook k X raw) (i : Fin raw) : Prop :=
  covered S (endpoints i) ∧ adverse X (endpointKey (endpoints i)) (book i)

theorem good_if_no_bad {raw : ℕ} (X : Source (u*v)) (S : Finset (Reduced (u*v)))
    (endpoints : Fin raw→Classes u v) (book : ArrayBook k X raw)
    (clean : ∀ z∈S,MainPrivateScreenRepresented.CleanNorm (u*v) z.a) (none : ∀ i,¬addressBad X S endpoints book i) :
    GoodTape (tapes X book) (covered S) endpoints [] := by
  apply good_from_length
  intro i h len good
  apply slot_good
  · rw [canonical_norm]
    exact clean _ good
  · rw [show h.length=i.val by simpa only [List.length_nil,zero_add] using len,fetch_known book i]
    exact fun bad => none i ⟨good,bad⟩


end LateAddressedSlots
set_option linter.hashCommand false in
#print axioms LateAddressedSlots.good_if_no_bad
