module

public import PrivateCheckedPhysicalRow
public import MainPrivateQuotaRun
public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. The physical private array assigns a five-screen
block to each raw slot. Independent source coins are addressed by
the positive norm and that slot's screen block, so their type is
the actual factor list computed by those screens. -/
noncomputable section
namespace PrivateAddressedSlots
open Finset MainPrivateScreenReports MainPrivateScreenScan MainPrivateScreenRepresented
open MainPrivateStoppedDriver MainPrivateQuotaRun
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow
open PrivateWordProduct (Records)
open MainInternalChildLoop (Outcome)
open scoped Classical BigOperators

set_option maxRecDepth 17000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

structure Context (N : ℕ) where
  level : ℕ
  fieldData : OriginalMainLocalCount.BaseFamily N level
  Q : ℕ
  r : ℕ
  coefficients : List (Option ℤ)
  bad : ℤ
  reserve : ℚ

abbrev Screen (N : ℕ) := PrivateExecutedScreenTape.Coins N
abbrev BoundedNorm (N : ℕ) := {a : Fin (N+1) // 0<a.val}

def endState {N : ℕ} (a : BoundedNorm N) (t : Screen N) : State a.val.val :=
  along (PrivateExecutedScreenTape.reports N t) printedOrder (initial a.val.val a.property)

abbrev SourceBook {N : ℕ} (X : Context N) :=
  (key : BoundedNorm N × Screen N) →
    RoutedPrivateFactorSearch.RowTape N X.Q X.r X.reserve (endState key.1 key.2).factors

instance sourceBookNonempty {N : ℕ} (X : Context N) : Nonempty (SourceBook X) := by
  have localLive (key : BoundedNorm N × Screen N) :
      Nonempty (RoutedPrivateFactorSearch.RowTape N X.Q X.r X.reserve (endState key.1 key.2).factors) :=
    Fintype.card_pos_iff.mp (PrivatePhysicalRow.rowCoinsPositive N X.Q X.r X.reserve _)
  exact ⟨fun key => Classical.choice (localLive key)⟩

abbrev SlotBook {N : ℕ} (X : Context N) := Screen N × SourceBook X
abbrev ArrayBook {N : ℕ} (X : Context N) (raw : ℕ) := Fin raw→SlotBook X

def fetch {N raw : ℕ} {X : Context N} (book : ArrayBook X raw) (i : ℕ) : SlotBook X :=
  if hi : i<raw then book ⟨i,hi⟩ else Classical.choice (inferInstance : Nonempty (SlotBook X))

theorem fetch_known {N raw : ℕ} {X : Context N} (book : ArrayBook X raw) (i : Fin raw) :
    fetch book i.val = book i := by
  simp only [fetch,dif_pos i.isLt]

def listResult {N : ℕ} (X : Context N) (a : BoundedNorm N) (b : SlotBook X) : Outcome N Records :=
  RoutedPrivateFactorSearch.run N X.level X.fieldData X.Q X.r X.coefficients X.bad X.reserve
    (endState a b.1).factors (b.2 (a,b.1))

def checkedReply {N : ℕ} (X : Context N) (a : BoundedNorm N) (b : SlotBook X) :
    DescentReply N Records :=
  match listResult X a b with
  | .failed => .discarded
  | .factor d proper => .factor ⟨d,proper⟩
  | .row ws =>
    if PrivateCheckedPhysicalRow.defect N X.Q X.r a.val.val (endState a b.1).factors (.row ws) then
      .discarded else .completed ws

theorem checked_usable {N : ℕ} (X : Context N) (a : BoundedNorm N) (b : SlotBook X) :
    usable (checkedReply X a b) ↔
      ¬PrivateCheckedPhysicalRow.defect N X.Q X.r a.val.val (endState a b.1).factors (listResult X a b) := by
  unfold checkedReply
  cases listResult X a b with
  | failed => simp [usable,PrivateCheckedPhysicalRow.defect]
  | factor d good => simp [usable,PrivateCheckedPhysicalRow.defect]
  | row ws =>
    by_cases h : PrivateCheckedPhysicalRow.defect N X.Q X.r a.val.val (endState a b.1).factors (.row ws)
    · simp [if_pos h,usable,h]
    · simp [if_neg h,usable,h]

def adverse {N : ℕ} (X : Context N) (a : BoundedNorm N) (b : SlotBook X) : Prop :=
  ¬safeAlong (PrivateExecutedScreenTape.reports N b.1) printedOrder (initial a.val.val a.property) ∨
    (launchable N (endState a b.1) ∧
      PrivateCheckedPhysicalRow.defect N X.Q X.r a.val.val (endState a b.1).factors (listResult X a b))

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

def tapes {raw : ℕ} (X : Context (u*v)) (book : ArrayBook X raw) : PublicTapes u v Records where
  reports history _ := PrivateExecutedScreenTape.reports (u*v) (fetch book history.length).1
  descend history endp actual _ :=
    if h : 0<endp.norm ∧ endp.norm≤u*v then
      let a : BoundedNorm (u*v) := ⟨⟨endp.norm,Nat.lt_succ_of_le h.2⟩,h.1⟩
      let b := fetch book history.length
      if actual.factors=(endState a b.1).factors then checkedReply X a b else .discarded
    else .discarded

theorem canonicalBounded (c : Classes u v) : (canonical c).norm≤u*v := by
  rw [canonical_norm]
  have zp := (classEquiv.symm c).leading_square_bound
  rw [pow_two] at zp
  have hu : 3≤u := Fact.out (p:=2<u)
  have hv : 3≤v := Fact.out (p:=2<v)
  have uv : 4≤u*v := by nlinarith only [hu,hv,Nat.mul_le_mul hu hv]
  by_contra! e
  have q := Nat.mul_self_lt_mul_self e
  have r := Nat.mul_le_mul_right (u*v) uv
  omega

def endpointKey (c : Classes u v) : BoundedNorm (u*v) :=
  ⟨⟨(canonical c).norm,Nat.lt_succ_of_le (canonicalBounded c)⟩,canonicalPositive c⟩

theorem state_eq {raw : ℕ} (X : Context (u*v)) (book : ArrayBook X raw)
    (history : List (NormRep u v)) (c : Classes u v) :
    executedState (tapes X book) history c = endState (endpointKey c) (fetch book history.length).1 := rfl

theorem descend_at {raw : ℕ} (X : Context (u*v)) (book : ArrayBook X raw)
    (history : List (NormRep u v)) (c : Classes u v)
    (cert : launchable (u*v) (executedState (tapes X book) history c)) :
    (tapes X book).descend history (canonical c) (executedState (tapes X book) history c) cert =
      checkedReply X (endpointKey c) (fetch book history.length) := by
  dsimp only [tapes]
  rw [dif_pos ⟨canonicalPositive c,canonicalBounded c⟩]
  change (if (executedState (tapes X book) history c).factors =
      (endState (endpointKey c) (fetch book history.length).1).factors then
        checkedReply X (endpointKey c) (fetch book history.length) else .discarded) = _
  rw [state_eq X book history c,if_pos rfl]

theorem slot_good {raw : ℕ} (X : Context (u*v)) (book : ArrayBook X raw)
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

end PrivateAddressedSlots
