module

public import MainPrivateCounterReserve

@[expose] public section

/-! Astra 6.2. The stopped private driver attains its printed row
quota whenever the original tape supplies the required good rows
and the full-tape prime prefixes fit their corresponding counters. -/
noncomputable section
namespace MainPrivateQuotaRun
open Finset MainRoutedSchedule RamifiedTranslation
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateScreenRepresented
open MainPrivateCounterReserve MainPrivateStoppedDriver
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiAdaptiveTranscript
open scoped Classical BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
variable {Row : Type*}

def count {α : Type*} {n : ℕ} (p : α → Prop) (data : Fin n→α) : ℕ :=
  ∑ i,debit (p (data i))

theorem count_succ {α : Type*} {n : ℕ} (p : α → Prop) (data : Fin (n+1)→α) :
    count p data = debit (p (data 0))+count p (fun i => data i.succ) :=
  Fin.sum_univ_succ _

structure ArrayReserve (caps : Caps) (used : Counts) {n : ℕ}
    (data : Fin n→Classes u v) : Prop where
  visits : ∀ j,used.visits j+count
    (fun c => prefixReady (u*v) (canonical c).norm printedOrder j) data ≤ caps.visits j
  launches : used.launches+count
    (fun c => allPass (u*v) (canonical c).norm printedOrder) data ≤ caps.launches

private theorem credit {n : ℕ} {data : Fin (n+1)→Classes u v} {caps : Caps} {used : Counts}
    (r : ArrayReserve caps used data) :
    Reserved (u*v) (canonical (data 0)).norm printedOrder caps used := by
  constructor
  · intro j
    have h := r.visits j
    rw [count_succ] at h
    omega
  · have h := r.launches
    rw [count_succ] at h
    omega

private theorem reserve_tail {n : ℕ} {data : Fin (n+1)→Classes u v}
    {caps : Caps} {used final : Counts} (r : ArrayReserve caps used data)
    (within : Within (u*v) (canonical (data 0)).norm printedOrder used final) :
    ArrayReserve caps final (fun i => data i.succ) := by
  constructor
  · intro j
    have h := r.visits j
    have w := within.visits j
    rw [count_succ] at h
    omega
  · have h := r.launches
    have w := within.launches
    rw [count_succ] at h
    omega

private theorem reserve_bump_row {n : ℕ} {data : Fin n→Classes u v}
    {caps : Caps} {used : Counts} (r : ArrayReserve caps used data) :
    ArrayReserve caps (bumpRow used) data :=
  ⟨r.visits,r.launches⟩

def profitable {N : ℕ} : Halt N → Prop
  | .rows | .factor _ => True
  | _ => False

def usable {N : ℕ} : DescentReply N Row → Prop
  | .discarded => False
  | _ => True

def executedState (tapes : PublicTapes u v Row) (history : List (NormRep u v)) (c : Classes u v) :
    State (canonical c).norm :=
  along (tapes.reports history (canonical c)) printedOrder
    (initial (canonical c).norm (canonicalPositive c))

private theorem launch_state {N a : ℕ} (caps : Caps) (reports : NumericalReports N)
    (order : List (Fin 5)) (counts : Counts) (initialState : State a)
    {final : Counts} {state : State a} {cert : launchable N state}
    (success : scan caps reports order counts initialState = .launch final state cert) :
    state = along reports order initialState := by
  induction order generalizing initialState counts with
  | nil =>
    unfold scan at success
    split at success
    · split at success
      · cases success
        rfl
      · contradiction
    · contradiction
  | cons j rest ih =>
    unfold scan at success
    split at success
    · dsimp only [] at success
      split at success
      · exact ih _ _ success
      · contradiction
    · contradiction

structure GoodSlot (tapes : PublicTapes u v Row) (history : List (NormRep u v))
    (c : Classes u v) : Prop where
  clean : CleanNorm (u*v) (canonical c).norm
  reports : safeAlong (tapes.reports history (canonical c)) printedOrder (initial (canonical c).norm (canonicalPositive c))
  descent : ∀ cert,usable (tapes.descend history (canonical c) (executedState tapes history c) cert)

def GoodTape (tapes : PublicTapes u v Row) (good : Classes u v→Prop) :
    {n : ℕ} → (Fin n→Classes u v) → List (NormRep u v) → Prop
  | 0, _, _ => True
  | _+1, data, history =>
    (good (data 0) → GoodSlot tapes history (data 0)) ∧
      GoodTape tapes good (fun i => data i.succ) (canonical (data 0)::history)

theorem goodTape_succ (tapes : PublicTapes u v Row) (good : Classes u v→Prop)
    {n : ℕ} (data : Fin (n+1)→Classes u v) (history : List (NormRep u v)) :
    GoodTape tapes good data history ↔
      ((good (data 0) → GoodSlot tapes history (data 0)) ∧
      GoodTape tapes good (fun i => data i.succ) (canonical (data 0)::history)) := Iff.rfl

attribute [irreducible] GoodTape

private theorem step_outcome (c : Classes u v) (caps : Caps) (used : Counts)
    (history : List (NormRep u v)) (tapes : PublicTapes u v Row) (good : Classes u v→Prop)
    (input : good c → GoodSlot tapes history c)
    (bounds : ∀ (j : Fin 5) p,Tagged (u*v) j p → p≤cutoff (u*v) j)
    (room : Reserved (u*v) (canonical c).norm printedOrder caps used) :
    match attempt caps tapes history used (canonical c) with
    | .halted reason => profitable reason
    | .discarded final => Within (u*v) (canonical c).norm printedOrder used final ∧ ¬good c
    | .retained final _ =>
      ∃ intermediate,Within (u*v) (canonical c).norm printedOrder used intermediate ∧
        final=bumpRow intermediate := by
  by_cases unit : IsUnit ((canonical c).norm : A u v)
  · let reports := tapes.reports history (canonical c)
    let init := initial (canonical c).norm (canonicalPositive c)
    have safe := printed_accounted caps reports used init room bounds
    have found (h : good c) : ∃ final state cert,
        scan caps reports printedOrder used init = .launch final state cert := by
      have clean := (input h).clean
      have space := room_clean clean room
      exact printed_scan_clean caps reports clean used init space.1 space.2 ((input h).reports)
    unfold attempt
    rw [dif_pos unit]
    generalize eq : scan caps reports printedOrder used init = outcome at safe
    cases outcome with
    | stopped reason => exact safe.elim
    | discarded final =>
      refine ⟨safe,?_⟩
      intro hc
      obtain ⟨f,s,h,e⟩ := found hc
      rw [eq] at e
      contradiction
    | launch final state cert =>
      have reached := launch_state caps reports printedOrder used init eq
      change state=executedState tapes history c at reached
      subst state
      cases e : tapes.descend history (canonical c) (executedState tapes history c) cert with
      | discarded =>
        simp only [e]
        refine ⟨safe,?_⟩
        intro hc
        have h := (input hc).descent cert
        rw [e] at h
        exact h
      | completed _ => simp only [e]; exact ⟨final,safe,rfl⟩
      | factor _ => simp only [e]; exact trivial
  · simp only [attempt,dif_neg unit,check_canonical_nonunit c unit,profitable]

private theorem body_quota (caps : Caps) (tapes : PublicTapes u v Row)
    (good : Classes u v → Prop)
    (bounds : ∀ (j : Fin 5) p,Tagged (u*v) j p → p≤cutoff (u*v) j) :
    ∀ {n : ℕ} (data : Fin n→Classes u v) (history : List (NormRep u v)) (used : Counts),
      GoodTape tapes good data history → ArrayReserve caps used data →
      caps.rows≤used.rows+count good data →
      profitable (run (body caps tapes n history used) (canonical ∘ data)).result := by
  intro n
  induction n with
  | zero =>
    intro data history used _ _ enough
    have rows : caps.rows≤used.rows := by simpa [count] using enough
    simp [body,rows,run,profitable]
  | succ n ih =>
    intro data history used source budget enough
    by_cases rows : caps.rows≤used.rows
    · simp [body,rows,run,profitable]
    rw [goodTape_succ] at source
    let c := data 0
    have begin := step_outcome c caps used history tapes good source.1 bounds (credit budget)
    rw [count_succ] at enough
    unfold body
    rw [if_neg rows]
    simp only [run,Function.comp_apply]
    change profitable (run
      (match attempt caps tapes history used (canonical c) with
      | .discarded f => body caps tapes n (canonical c::history) f
      | .retained f _ => body caps tapes n (canonical c::history) f
      | .halted reason => .done reason) (canonical ∘ fun i => data i.succ)).result
    cases e : attempt caps tapes history used (canonical c) with
    | halted reason => rw [e] at begin; exact begin
    | discarded final =>
      rw [e] at begin
      have d : debit (good c)=0 := if_neg begin.2
      have roweq := begin.1.rows
      have quota : caps.rows≤final.rows+count good (fun i => data i.succ) := by
        change caps.rows≤used.rows+(debit (good c)+count good (fun i => data i.succ)) at enough
        omega
      exact ih (fun i => data i.succ) _ final source.2 (reserve_tail budget begin.1) quota
    | retained final row =>
      rw [e] at begin
      obtain ⟨mid,acc,rfl⟩ := begin
      have d : debit (good c)≤1 := by by_cases h : good c <;> simp [debit,h]
      have roweq := acc.rows
      have quota : caps.rows≤(bumpRow mid).rows+count good (fun i => data i.succ) := by
        change caps.rows≤used.rows+(debit (good c)+count good (fun i => data i.succ)) at enough
        change caps.rows≤(mid.rows+1)+count good (fun i => data i.succ)
        omega
      exact ih (fun i => data i.succ) _ (bumpRow mid) source.2 (reserve_bump_row (reserve_tail budget acc)) quota

theorem reached_quota {n : ℕ} (caps : Caps) (tapes : PublicTapes u v Row)
    (good : Classes u v→Prop)
    (bounds : ∀ (j : Fin 5) p,Tagged (u*v) j p → p≤cutoff (u*v) j)
    (I : Classes u v) (ends : Fin n→Classes u v)
    (source : GoodTape tapes good ends [])
    (budget : ArrayReserve caps zeroCounts ends) (enough : caps.rows≤count good ends) :
    profitable (recorded n caps tapes I ends).result := by
  unfold recorded start
  by_cases unit : IsUnit ((canonical I).norm : A u v)
  · rw [if_pos unit]
    exact body_quota caps tapes good bounds ends [] zeroCounts source budget (by simpa [zeroCounts] using enough)
  · rw [if_neg unit,check_canonical_nonunit I unit]
    exact trivial

end MainPrivateQuotaRun
