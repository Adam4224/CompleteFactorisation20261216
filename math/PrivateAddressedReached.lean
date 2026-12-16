module

public import PrivateAddressedTapeReplay
public import Batteries.Tactic.OpenPrivate
import all MainPrivateQuotaRun

@[expose] public section

/-! Astra 6.2. The actual driver consults the addressed physical
response exactly at the cumulative factor list of a reached launch. -/
noncomputable section
namespace PrivateAddressedReached
open MainPrivateScreenReports MainPrivateScreenScan
open MainPrivateStoppedDriver MainPrivateQuotaRun
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open PrivateAddressedSlots
open scoped Classical
open private launch_state from MainPrivateQuotaRun
set_option maxRecDepth 15500
set_option maxHeartbeats 3000000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem reports_at {raw : ℕ} (X : Context (u*v)) (coins : ArrayBook X raw)
    (i : Fin raw) (history : List (NormRep u v)) (hlen : history.length=i.val) (endpoint : NormRep u v) :
    (tapes X coins).reports history endpoint = PrivateExecutedScreenTape.reports (u*v) (coins i).1 := by
  dsimp only [tapes]
  rw [hlen,fetch_known]

theorem launch_reply {raw : ℕ} (X : Context (u*v)) (coins : ArrayBook X raw)
    (i : Fin raw) (history : List (NormRep u v)) (hlen : history.length=i.val)
    (c : Classes u v) (unit : IsUnit ((canonical c).norm : A u v))
    (caps : Caps) (counts final : Counts) (s : State (canonical c).norm) (ready : launchable (u*v) s)
    (launched : scan caps (PrivateExecutedScreenTape.reports (u*v) (coins i).1) printedOrder counts
       (initial (canonical c).norm (canonicalPositive c)) = .launch final s ready) :
    attempt caps (tapes X coins) history counts (canonical c) =
      match checkedReply X (endpointKey c) (coins i) with
      | .discarded => .discarded final
      | .completed row => .retained (bumpRow final) row
      | .factor d => .halted (.factor d) := by
  have st : s=endState (endpointKey c) (coins i).1 := launch_state _ _ _ _ _ launched
  have actual : executedState (tapes X coins) history c=s := by
    rw [state_eq X coins history c,hlen,fetch_known,st]
  unfold attempt
  rw [dif_pos unit,reports_at X coins i history hlen]
  have pass : scan caps (PrivateExecutedScreenTape.reports (u*v) (coins i).1) printedOrder counts
       (initial (canonical c).norm (normPositive (canonical c) unit)) = .launch final s ready := launched
  rw [pass]
  dsimp only []
  have eq :
      (tapes X coins).descend history (canonical c) s ready = checkedReply X (endpointKey c) (coins i) := by
    have anyState (w : State (canonical c).norm) (hw : launchable (u*v) w)
        (same : executedState (tapes X coins) history c=w) :
        (tapes X coins).descend history (canonical c) w hw = checkedReply X (endpointKey c) (coins i) := by
      subst w
      have atState := descend_at X coins history c hw
      rw [hlen,fetch_known] at atState
      exact atState
    exact anyState s ready actual
  rw [eq]
  cases checkedReply X (endpointKey c) (coins i) <;> rfl

theorem descend_completed_source {raw : ℕ} (X : Context (u*v)) (coins : ArrayBook X raw)
    (history : List (NormRep u v)) (endpoint : NormRep u v) (st : State endpoint.norm)
    (ready : launchable (u*v) st) (ws : PrivateWordProduct.Records)
    (ret : (tapes X coins).descend history endpoint st ready = .completed ws) :
    ∃ bits : RoutedPrivateFactorSearch.RowTape (u*v) X.Q X.r X.reserve st.factors,
      RoutedPrivateFactorSearch.run (u*v) X.level X.fieldData X.Q X.r X.coefficients X.bad X.reserve st.factors bits =
        .row ws := by
  by_cases h : 0<endpoint.norm ∧ endpoint.norm≤u*v
  · let a : BoundedNorm (u*v) := ⟨⟨endpoint.norm,Nat.lt_succ_of_le h.2⟩,h.1⟩
    let book := fetch coins history.length
    have real :
        (if st.factors=(endState a book.1).factors then checkedReply X a book else .discarded) =
            .completed ws := by
      simpa only [tapes,dif_pos h] using ret
    by_cases e : st.factors=(endState a book.1).factors
    · rw [if_pos e] at real
      unfold checkedReply at real
      cases out : listResult X a book with
      | failed => simp only [out] at real; cases real
      | factor d proper => simp only [out] at real; cases real
      | row rs =>
        by_cases d : PrivateCheckedPhysicalRow.defect (u*v) X.Q X.r a.val.val (endState a book.1).factors (.row rs)
        · simp only [out,if_pos d] at real; cases real
        · have same : rs=ws := by simpa only [out,if_neg d,DescentReply.completed.injEq] using real
          subst ws
          have localRun (fs : SmallPart.Factors) (equal : fs=(endState a book.1).factors) :
              ∃ b : RoutedPrivateFactorSearch.RowTape (u*v) X.Q X.r X.reserve fs,
                RoutedPrivateFactorSearch.run (u*v) X.level X.fieldData X.Q X.r X.coefficients X.bad X.reserve fs b =
                  .row rs := by
            subst fs
            exact ⟨book.2 (a,book.1),out⟩
          exact localRun st.factors e
    · rw [if_neg e] at real
      contradiction
  · simp only [tapes,dif_neg h] at ret; cases ret

end PrivateAddressedReached
