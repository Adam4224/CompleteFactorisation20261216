module

public import ReachedProductMeanDraft
public import LatePrivateReports

@[expose] public section

/-! Astra 6.2. The five capped screens on the successive actual
remainders. The next stage receives the original scan result, including
its counters, factor list, and any reason for stopping. -/
noncomputable section
namespace ReachedFiveScreenScan
open FairStoppedSuffix FairStoppedSuffix.Reader ReachedProductMeanDraft
open MainPrivateScreenScan MainPrivateScreenReports
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

abbrev Gate (N : ℕ) := ∀ (j : Fin 5) (a : ℕ), 0<a → Reader (Report N j a)

def finish {N a : ℕ} (caps : Caps) (used : Counts) (s : State a) : ScanResult N a :=
  if good : launchable N s then
    if used.launches<caps.launches then .launch (bumpLaunch used) s good else .stopped .launch
  else .discarded used

def reached {N a : ℕ} (caps : Caps) (gate : Gate N) :
    List (Fin 5) → Counts → State a → Reader (ScanResult N a)
  | [], used, s => .done (finish caps used s)
  | j::js, used, s =>
    if used.visits j < caps.visits j then
      (gate j s.remaining s.remaining_pos).bind fun r =>
        let next := advance s r
        let c := bumpVisit used j
        if passes N j next then reached caps gate js c next else .done (.discarded c)
    else .done (.stopped (.visit j))

variable {N a : ℕ} {T : Fin 5→Type} [∀j, Fintype (T j)] [∀j, Nonempty (T j)]
variable (report : PrivateScreenTape.Reports N T)

def packed (caps : Caps) :
    (js : List (Fin 5)) → Counts → State a → PrivateScreenTape.Tape T js → ScanResult N a
  | [], used, s, _ => finish caps used s
  | j::rest, used, s, bits =>
    if used.visits j < caps.visits j then
      let next := advance s (report j s.remaining s.remaining_pos bits.1)
      let c := bumpVisit used j
      if passes N j next then packed caps rest c next bits.2 else .discarded c
    else .stopped (.visit j)

theorem ordered (caps : Caps) (table : PrivateScreenTape.Table T)
    (js : List (Fin 5)) (used : Counts) (s : State a) :
    packed report caps js used s (PrivateScreenTape.orderedTape table js) =
      scan caps (PrivateScreenTape.reportsView report table) js used s := by
  induction js generalizing used s with
  | nil => rfl
  | cons j rest ih =>
    simp only [packed,scan,PrivateScreenTape.orderedTape,PrivateScreenTape.reportsView]
    rw [ih]
    exact ite_congr rfl (fun _ => ite_cond_congr rfl) (fun _ => rfl)

private theorem inhabitedTape (js : List (Fin 5)) : Nonempty (PrivateScreenTape.Tape T js) := by
  induction js with
  | nil => exact ⟨PUnit.unit⟩
  | cons j rest ih => exact ⟨Classical.choice (inferInstance : Nonempty (T j)),Classical.choice ih⟩

theorem law (caps : Caps) (gate : Gate N)
    (localLaw : ∀ j b p (w : Report N j b → ℝ),
      (gate j b p).mean w = avg (fun z : T j => w (report j b p z)))
    (js : List (Fin 5)) (used : Counts) (s : State a) (pay : ScanResult N a → ℝ) :
    (reached caps gate js used s).mean pay =
      avg (fun t : PrivateScreenTape.Tape T js => pay (packed report caps js used s t)) := by
  induction js generalizing used s with
  | nil =>
    exact (avg_const PUnit _).symm
  | cons j rest ih =>
    letI := inhabitedTape (T:=T) rest
    letI := inhabitedTape (T:=T) (j::rest)
    by_cases room : used.visits j < caps.visits j
    · simp only [reached,packed,if_pos room,mean_bind]
      rw [localLaw]
      let choose (z : T j) (t : PrivateScreenTape.Tape T rest) :=
        let next := advance s (report j s.remaining s.remaining_pos z)
        pay (if passes N j next then packed report caps rest (bumpVisit used j) next t
          else .discarded (bumpVisit used j))
      change _ = avg (fun w : T j × PrivateScreenTape.Tape T rest => choose w.1 w.2)
      rw [avg_prod choose]
      congr 1
      funext z
      dsimp only [choose]
      split
      · exact ih _ _
      · exact (avg_const (PrivateScreenTape.Tape T rest) _).symm
    · simp only [reached,packed,if_neg room,mean]
      exact (avg_const (PrivateScreenTape.Tape T (j::rest)) _).symm

theorem printed (caps : Caps) (gate : Gate N)
    (localLaw : ∀ j b p (w : Report N j b → ℝ),
      (gate j b p).mean w = avg (fun z : T j => w (report j b p z)))
    (used : Counts) (s : State a) (pay : ScanResult N a → ℝ) :
    (reached caps gate printedOrder used s).mean pay =
      avg (fun t : PrivateScreenTape.Table T =>
        pay (scan caps (PrivateScreenTape.reportsView report t) printedOrder used s)) := by
  rw [law report caps gate localLaw]
  let e := PrivateScreenTape.printedEquiv T
  rw [←avg_equiv e]
  exact congrArg avg (funext (fun t => congrArg pay (ordered report caps t printedOrder used s)))

end ReachedFiveScreenScan
set_option linter.hashCommand false in
#print axioms ReachedFiveScreenScan.printed
