module

public import LateAddressedSlots
public import LatePrivatePhysicalSearchCode
public import MainPrivateRecordedRows

@[expose] public section

/-! Astra 6.2. Follow each retained public slot back to the launched, cached
factor-list search on that same norm and limiting field. -/
noncomputable section
namespace LatePrivateRowTrace
open LateAddressedSlots
open PrivateAddressedSlots (BoundedNorm)
open MainPrivateScreenReports MainPrivateStoppedDriver MainPrivateQuotaRun
open MainPrivateScreenScan KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open PrivateWordProduct (Records)
open LatePrivatePhysicalSearch (Addresses run)
open scoped Classical
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096

def engine (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ) :
    Source N where
  Q := Q
  r := r
  Coins := Addresses k N Q r
  finite _ := inferInstance
  live _ := inferInstance
  run := LatePrivatePhysicalSearch.physicalRun k N n Q r f xs fieldBad

variable {k u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem descend_completed_source {raw : ℕ} (X : Source (u*v)) (coins : ArrayBook k X raw)
    (history : List (NormRep u v)) (endpoint : NormRep u v) (st : State endpoint.norm)
    (ready : launchable (u*v) st) (ws : PrivateWordProduct.Records)
    (ret : (tapes X coins).descend history endpoint st ready = .completed ws) :
    ∃ bits : X.Coins st.factors,
      X.run st.factors bits =
        .row ws := by
  by_cases h : 0<endpoint.norm ∧ endpoint.norm≤u*v
  · let a : BoundedNorm (u*v) := ⟨⟨endpoint.norm,Nat.lt_succ_of_le h.2⟩,h.1⟩
    let book := fetch coins history.length
    have real :
        (if st.factors=(endState k a book.1).factors then checkedReply X a book else .discarded) =
            .completed ws := by
      simpa only [tapes,dif_pos h] using ret
    by_cases e : st.factors=(endState k a book.1).factors
    · rw [if_pos e] at real
      unfold checkedReply at real
      cases out : listResult X a book with
      | failed => simp only [out] at real; cases real
      | factor d proper => simp only [out] at real; cases real
      | row rs =>
        by_cases d : PrivateCheckedPhysicalRow.defect (u*v) X.Q X.r a.val.val (endState k a book.1).factors (.row rs)
        · simp only [out,if_pos d] at real; cases real
        · have same : rs=ws := by simpa only [out,if_neg d,DescentReply.completed.injEq] using real
          subst ws
          have localRun (fs : SmallPart.Factors) (equal : fs=(endState k a book.1).factors) :
              ∃ b : X.Coins fs,
                X.run fs b =
                  .row rs := by
            subst fs
            exact ⟨book.2 (a,book.1),out⟩
          exact localRun st.factors e
    · rw [if_neg e] at real
      contradiction
  · simp only [tapes,dif_neg h] at ret; cases ret

theorem retained {raw : ℕ} (X : Source (u*v)) (book : ArrayBook k X raw) (caps : Caps)
    (I : Classes u v) (ends : Fin raw→Classes u v) :
    ∀i ws,(i,ws)∈(recorded raw caps (tapes X book) I ends).retained →
      ∃s : State (canonical (ends i)).norm,launchable (u*v) s ∧
        ∃bits : X.Coins s.factors, X.run s.factors bits=.row ws := by
  apply MainPrivateRecordedRows.retained_sound caps (tapes X book) I ends
    (fun z ws=>∃s : State z.norm,launchable (u*v) s ∧ ∃bits : X.Coins s.factors,X.run s.factors bits=.row ws)
  intro hist z s ready ws reply
  exact ⟨s,ready,descend_completed_source X book hist z s ready ws reply⟩

end LatePrivateRowTrace
set_option linter.hashCommand false in
#print axioms LatePrivateRowTrace.retained
