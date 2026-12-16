module

public import MainPrivateStoppedDriver

@[expose] public section

/-! Astra 6.2. Every actual counter spends a slot only if that
slot meets the preceding true prime-count screens. -/
noncomputable section
namespace MainPrivateCounterReserve
open Finset MainRoutedSchedule PrivateWindowPopulations MainPrivateScreenReports MainPrivateScreenRepresented MainPrivateScreenScan
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

def debit (P : Prop) : ℕ := if P then 1 else 0

theorem debit_mono {P Q : Prop} (h : P → Q) : debit P≤debit Q := by
  by_cases e : P
  · simp [debit,e,h e]
  · simp [debit,e]

def prefixReady (N a : ℕ) : List (Fin 5) → Fin 5 → Prop
  | [], _ => False
  | j::rest,k => k=j ∨ truePass N a j ∧ prefixReady N a rest k

def allPass (N a : ℕ) (schedule : List (Fin 5)) : Prop :=
  ∀ j∈schedule,truePass N a j

theorem prefix_mem {N a : ℕ} {L : List (Fin 5)} {k : Fin 5} (h : prefixReady N a L k) : k∈L := by
  induction L with
  | nil => exact h.elim
  | cons j rest ih =>
    rcases h with he | ⟨_,ht⟩
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (ih ht))

private theorem prefix_head {N a : ℕ} {j : Fin 5} {L : List (Fin 5)} :
    prefixReady N a (j::L) j := Or.inl rfl

private theorem head_debit (c : Counts) (a N : ℕ) (j : Fin 5) (rest : List (Fin 5))
    (k : Fin 5) :
    (bumpVisit c j).visits k ≤ c.visits k+debit (prefixReady N a (j::rest) k) := by
  by_cases h : k=j
  · subst k
    simp [bumpVisit,debit,prefix_head]
  · simpa only [bumpVisit,Function.update_of_ne h] using
      (Nat.le_add_right (c.visits k) (debit (prefixReady N a (j::rest) k)))

private theorem step_debits (c : Counts) {a N : ℕ} {j : Fin 5} {rest : List (Fin 5)}
    (no : j∉rest) (pass : truePass N a j) (k : Fin 5) :
    (bumpVisit c j).visits k+debit (prefixReady N a rest k) =
      c.visits k+debit (prefixReady N a (j::rest) k) := by
  by_cases h : k=j
  · subst k
    have never : ¬prefixReady N a rest j := fun hp => no (prefix_mem hp)
    simp [bumpVisit,debit,prefix_head,never]
  · have equiv : prefixReady N a (j::rest) k ↔ prefixReady N a rest k := by simp [prefixReady,h,pass]
    simp only [bumpVisit,Function.update_of_ne h,equiv]

private theorem all_tail {N a : ℕ} {j : Fin 5} {rest : List (Fin 5)}
    (h : truePass N a j) :
    allPass N a rest ↔ allPass N a (j::rest) := by
  constructor
  · intro tail k hk
    rcases List.mem_cons.mp hk with e|m
    · exact e ▸ h
    · exact tail k m
  · intro all k hk
    exact all k (List.mem_cons_of_mem _ hk)

structure Within (N a : ℕ) (schedule : List (Fin 5)) (used final : Counts) : Prop where
  visits : ∀ k,final.visits k≤used.visits k+debit (prefixReady N a schedule k)
  launches : final.launches≤used.launches+debit (allPass N a schedule)
  rows : final.rows=used.rows

structure Reserved (N a : ℕ) (schedule : List (Fin 5)) (caps : Caps) (used : Counts) : Prop where
  visits : ∀ k,used.visits k+debit (prefixReady N a schedule k)≤caps.visits k
  launches : used.launches+debit (allPass N a schedule)≤caps.launches

def withinResult {N a : ℕ} (schedule : List (Fin 5)) (used : Counts) : ScanResult N a → Prop
  | .discarded final => Within N a schedule used final
  | .launch final _ _ => Within N a schedule used final
  | .stopped _ => False

theorem scan_accounted {N a : ℕ} (caps : Caps) (reports : NumericalReports N)
    (schedule : List (Fin 5)) (unique : schedule.Nodup)
    (used : Counts) (state : State a) (credit : Reserved N a schedule caps used)
    (bounds : ∀ (j : Fin 5) p, Tagged N j p → p≤cutoff N j) :
    withinResult schedule used (scan caps reports schedule used state) := by
  induction schedule generalizing used state with
  | nil =>
    have start : allPass N a [] := by simp [allPass]
    have space : used.launches<caps.launches := by
      have h := credit.launches
      simp only [debit,if_pos start] at h
      exact h
    unfold scan
    by_cases h : launchable N state
    · simp only [dif_pos h,if_pos space,withinResult]
      exact ⟨fun k => Nat.le_add_right _ _,by simp [bumpLaunch,debit,start],rfl⟩
    · simp only [dif_neg h,withinResult]
      exact ⟨fun k => Nat.le_add_right _ _,Nat.le_add_right _ _,rfl⟩
  | cons j rest ih =>
    have hUnique := List.nodup_cons.mp unique
    have space : used.visits j<caps.visits j := by
      have h := credit.visits j
      simp only [debit,if_pos (prefix_head (j:=j) (L:=rest) (N:=N) (a:=a))] at h
      exact h
    let next := advance state (reports j state.remaining state.remaining_pos)
    let used' := bumpVisit used j
    simp only [scan,if_pos space]
    change withinResult (j::rest) used
      (if passes N j next then scan caps reports rest used' next else .discarded used')
    by_cases h : passes N j next
    · rw [if_pos h]
      have pass := passes_sound next (bounds j) h
      have stayVisits := step_debits used hUnique.1 pass
      have stayLaunch : used'.launches+debit (allPass N a rest) =
          used.launches+debit (allPass N a (j::rest)) := by
        exact congrArg (fun n => used.launches+n) (congrArg debit (propext (all_tail pass)))
      have reserve' : Reserved N a rest caps used' :=
        ⟨fun k => (stayVisits k).le.trans (credit.visits k),stayLaunch.le.trans credit.launches⟩
      have H := ih hUnique.2 used' next reserve'
      have strong (f : Counts) (within : Within N a rest used' f) :
          Within N a (j::rest) used f := by
        exact ⟨fun k => (within.visits k).trans_eq (stayVisits k),
          within.launches.trans_eq stayLaunch,within.rows⟩
      cases e : scan caps reports rest used' next with
      | discarded f => rw [e] at H; exact strong f H
      | launch f _ _ => rw [e] at H; exact strong f H
      | stopped _ => rw [e] at H; exact H
    · rw [if_neg h]
      exact ⟨head_debit used a N j rest,Nat.le_add_right _ _,rfl⟩

theorem printed_accounted {N a : ℕ} (caps : Caps) (reports : NumericalReports N)
    (used : Counts) (state : State a) (credit : Reserved N a printedOrder caps used)
    (bounds : ∀ (j : Fin 5) p, Tagged N j p → p≤cutoff N j) :
    withinResult printedOrder used (scan caps reports printedOrder used state) :=
  scan_accounted caps reports printedOrder (by decide) used state credit bounds

theorem all_pass_of_clean {N a : ℕ} (c : CleanNorm N a) : allPass N a printedOrder :=
  fun j _ => c.quota j

theorem room_clean {N a : ℕ} {caps : Caps} {used : Counts} (c : CleanNorm N a)
    (credit : Reserved N a printedOrder caps used) :
    (∀ j,used.visits j<caps.visits j) ∧ used.launches<caps.launches := by
  have each : ∀ (L : List (Fin 5)) (k : Fin 5), k∈L → prefixReady N a L k := by
    intro L
    induction L with
    | nil => simp
    | cons j rest ih =>
      intro k hk
      rcases List.mem_cons.mp hk with e|h
      · exact Or.inl e
      · exact Or.inr ⟨c.quota j,ih k h⟩
  constructor
  · intro j
    have all : ∀ j : Fin 5,j∈printedOrder := by decide
    have cr := credit.visits j
    simp only [debit,if_pos (each printedOrder j (all j))] at cr
    exact cr
  · have cr := credit.launches
    simp only [debit,if_pos (all_pass_of_clean c)] at cr
    exact cr

end MainPrivateCounterReserve
