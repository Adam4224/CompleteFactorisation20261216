module

public import MainPrivateScreenRepresented

@[expose] public section

/-! Astra 6.2. The five screens, their shared visit counters and the
separate launch counter act on the verified reports before descent. -/
noncomputable section
namespace MainPrivateScreenScan
open Finset MainPrivateScreenReports MainPrivateScreenRepresented
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

structure Caps where
  visits : Fin 5 → ℕ
  launches : ℕ
  rows : ℕ

structure Counts where
  visits : Fin 5 → ℕ
  launches : ℕ
  rows : ℕ

def zeroCounts : Counts := ⟨fun _ => 0,0,0⟩

def bumpVisit (c : Counts) (j : Fin 5) : Counts :=
  {c with visits := Function.update c.visits j (c.visits j+1)}

def bumpLaunch (c : Counts) : Counts := {c with launches := c.launches+1}

def bumpRow (c : Counts) : Counts := {c with rows := c.rows+1}

inductive Exhaustion
  | raw | visit (j : Fin 5) | launch

abbrev NumericalReports (N : ℕ) := ∀ j : Fin 5,∀ a : ℕ,0<a → Report N j a

inductive ScanResult (N a : ℕ)
  | discarded (used : Counts)
  | stopped (reason : Exhaustion)
  | launch (used : Counts) (state : State a) (certificate : launchable N state)

def printedOrder : List (Fin 5) := [0,1,2,3,4]

def scan {N a : ℕ} (caps : Caps) (reports : NumericalReports N) :
    List (Fin 5) → Counts → State a → ScanResult N a
  | [], used, state =>
    if good : launchable N state then
      if used.launches<caps.launches then .launch (bumpLaunch used) state good else .stopped .launch
    else .discarded used
  | j::rest, used, state =>
    if used.visits j<caps.visits j then
      let next := advance state (reports j state.remaining state.remaining_pos)
      let used' := bumpVisit used j
      if passes N j next then scan caps reports rest used' next else .discarded used'
    else .stopped (.visit j)

/-- This reference reads numerical reports at successive actual
residuals. It does not replace those reports by fresh factorizations. -/
def along {N a : ℕ} (reports : NumericalReports N) : List (Fin 5) → State a → State a
  | [], state => state
  | j::rest, state => along reports rest (advance state (reports j state.remaining state.remaining_pos))

def safeAlong {N a : ℕ} (reports : NumericalReports N) : List (Fin 5) → State a → Prop
  | [], _ => True
  | j::rest, state =>
    Safe (reports j state.remaining state.remaining_pos) ∧
      safeAlong reports rest (advance state (reports j state.remaining state.remaining_pos))

private theorem scan_clean {N a : ℕ} (caps : Caps) (reports : NumericalReports N)
    (clean : CleanNorm N a) (schedule : List (Fin 5)) (distinct : schedule.Nodup)
    (used : Counts) (state : State a)
    (rooms : ∀ j∈schedule,used.visits j<caps.visits j) (openLaunch : used.launches<caps.launches)
    (safe : safeAlong reports schedule state)
    (finish : launchable N (along reports schedule state)) :
    ∃ final : Counts,
      scan caps reports schedule used state = .launch final (along reports schedule state) finish := by
  induction schedule generalizing used state with
  | nil =>
    refine ⟨bumpLaunch used,?_⟩
    change launchable N state at finish
    simp [scan,along,finish,openLaunch]
  | cons j rest ih =>
    have hn := List.nodup_cons.mp distinct
    have openJ := rooms j (List.mem_cons_self ..)
    let next := advance state (reports j state.remaining state.remaining_pos)
    let used' := bumpVisit used j
    have pass : passes N j next := covered_passes clean j state (reports j state.remaining state.remaining_pos) safe.1
    have remainingRoom (k : Fin 5) (hk : k∈rest) : used'.visits k<caps.visits k := by
      have different : k≠j := fun e => hn.1 (e ▸ hk)
      simpa [used',bumpVisit,Function.update_of_ne different] using rooms k (List.mem_cons_of_mem _ hk)
    obtain ⟨final,reached⟩ := ih hn.2 used' next remainingRoom openLaunch safe.2 finish
    refine ⟨final,?_⟩
    simpa [scan,along,openJ,pass,used',next] using reached

theorem printed_scan_clean {N a : ℕ} (caps : Caps) (reports : NumericalReports N)
    (clean : CleanNorm N a) (used : Counts) (state : State a)
    (room : ∀ j,used.visits j<caps.visits j) (openLaunch : used.launches<caps.launches)
    (safe : safeAlong reports printedOrder state) :
    ∃ final : Counts,∃ result : State a,∃ verified : launchable N result,
      scan caps reports printedOrder used state = .launch final result verified := by
  have endReady : launchable N (along reports printedOrder state) := by
    have tail := safe.2.2.2.2.1
    exact covered_launches clean _ _ tail
  have distinct : printedOrder.Nodup := by decide
  obtain ⟨final,hf⟩ := scan_clean caps reports clean printedOrder distinct used state
    (fun j _ => room j) openLaunch safe endReady
  exact ⟨final,along reports printedOrder state,endReady,hf⟩

end MainPrivateScreenScan
