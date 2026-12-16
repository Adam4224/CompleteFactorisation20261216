module

public import MainPrivateScreenScan
public import KalaiPhysicalPrivateRow
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Astra 6.2. The printed private raw, window, launch and row
counters execute on canonical public endpoints and fixed public tapes. -/
noncomputable section
namespace MainPrivateStoppedDriver
open Finset KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiAdaptiveTranscript RamifiedTranslation
open MainPrivateScreenReports MainPrivateScreenRepresented MainPrivateScreenScan
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000

def ceilQuot (n d : ℕ) := (n+d-1)/d

def printedRaw (N : ℕ) : ℕ :=
  2^ceilQuot (76769986811*FifthWindowCase.timeBits N) 36520000000

def printedCounter (N j : ℕ) : ℕ :=
  2^ceilQuot ((38384993411-3446400000*j)*FifthWindowCase.timeBits N) 18260000000

def printedCaps (N columns : ℕ) : Caps :=
  ⟨fun j => printedCounter N j.val,printedCounter N 5,2^Nat.clog 2 (8*columns)⟩

theorem printedRows_dominate (N columns : ℕ) : 8*columns ≤ (printedCaps N columns).rows :=
  Nat.le_pow_clog (by decide) _

inductive Halt (N : ℕ)
  | rows
  | exhaustion (reason : Exhaustion)
  | invalidNorm
  | factor (d : {d : ℕ // proper N d})

inductive DescentReply (N : ℕ) (Row : Type*)
  | discarded
  | completed (row : Row)
  | factor (d : {d : ℕ // proper N d})

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
variable {Row : Type*}

/-- Fix all public bits. The reports and descent see the canonical
endpoint, the earlier public endpoints, and the verified factor list. -/
structure PublicTapes (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] (Row : Type*) where
  reports : List (NormRep u v) → NormRep u v → NumericalReports (u*v)
  descend : List (NormRep u v) → (endpoint : NormRep u v) →
    (verified : State endpoint.norm) → launchable (u*v) verified → DescentReply (u*v) Row

inductive SlotReply (N : ℕ) (Row : Type*)
  | discarded (used : Counts)
  | retained (used : Counts) (row : Row)
  | halted (reason : Halt N)

def checkNorm (N a : ℕ) : Halt N :=
  if h : proper N (a.gcd N) then .factor ⟨a.gcd N,h⟩ else .invalidNorm

theorem check_canonical_nonunit (c : Classes u v)
    (h : ¬IsUnit ((canonical c).norm : A u v)) :
    checkNorm (u*v) (canonical c).norm =
      .factor ⟨(canonical c).norm.gcd (u*v),norm_divisor c h⟩ := by
  simp only [checkNorm,dif_pos (norm_divisor c h)]

theorem normPositive (endp : NormRep u v) (unit : IsUnit (endp.norm : A u v)) :
    0<endp.norm := by
  by_contra h
  have zero : endp.norm=0 := Nat.eq_zero_of_not_pos h
  have impossible : IsUnit (0 : A u v) := by simpa only [zero,Nat.cast_zero] using unit
  exact not_isUnit_zero impossible

theorem canonicalPositive (c : Classes u v) : 0<(canonical c).norm := by
  rw [canonical_norm]
  exact (classEquiv.symm c).positive

def attempt (caps : Caps) (tapes : PublicTapes u v Row)
    (history : List (NormRep u v)) (used : Counts) (endp : NormRep u v) :
    SlotReply (u*v) Row :=
  if unit : IsUnit (endp.norm : A u v) then
    match scan caps (tapes.reports history endp) printedOrder used (initial endp.norm (normPositive endp unit)) with
    | .discarded c => .discarded c
    | .stopped reason => .halted (.exhaustion reason)
    | .launch c state checked =>
      match tapes.descend history endp state checked with
      | .discarded => .discarded c
      | .completed row => .retained (bumpRow c) row
      | .factor d => .halted (.factor d)
  else .halted (checkNorm (u*v) endp.norm)

theorem clean_attempt_retained (caps : Caps) (tapes : PublicTapes u v Row)
    (history : List (NormRep u v)) (used : Counts) (endp : NormRep u v) (row : Row)
    (unit : IsUnit (endp.norm : A u v)) (clean : CleanNorm (u*v) endp.norm)
    (room : ∀ j,used.visits j<caps.visits j) (openLaunch : used.launches<caps.launches)
    (safe : safeAlong (tapes.reports history endp) printedOrder (initial endp.norm (normPositive endp unit)))
    (complete : ∀ state checked,tapes.descend history endp state checked = .completed row) :
    ∃ next,attempt caps tapes history used endp = .retained next row := by
  obtain ⟨used',state,certificate,success⟩ :=
    printed_scan_clean caps (tapes.reports history endp) clean used (initial endp.norm (normPositive endp unit))
      room openLaunch safe
  refine ⟨bumpRow used',?_⟩
  simp only [attempt,dif_pos unit,success,complete]

def keep {N : ℕ} : SlotReply N Row → Option Row
  | .retained _ row => some row
  | _ => none

/-- Every raw slot consumes its fixed fresh private endpoint at most
once. Within that slot both driver callbacks refer to the same pure
public attempt, which uses the public reports for the reached residuals. -/
def body (caps : Caps) (tapes : PublicTapes u v Row) :
    (raw : ℕ) → List (NormRep u v) → Counts → Driver (NormRep u v) Row (Halt (u*v)) raw
  | 0, _, used =>
    if caps.rows≤used.rows then .done .rows else .done (.exhaustion .raw)
  | n+1, history, used =>
    if caps.rows≤used.rows then .done .rows else
      .next (fun endp => keep (attempt caps tapes history used endp))
        (fun endp =>
          match attempt caps tapes history used endp with
          | .discarded c => body caps tapes n (endp::history) c
          | .retained c _ => body caps tapes n (endp::history) c
          | .halted reason => .done reason)

def start (raw : ℕ) (caps : Caps) (tapes : PublicTapes u v Row) (shared : Classes u v) :
    Driver (NormRep u v) Row (Halt (u*v)) raw :=
  if IsUnit ((canonical shared).norm : A u v) then body caps tapes raw [] zeroCounts
  else .done (checkNorm (u*v) (canonical shared).norm)

def recorded (raw : ℕ) (caps : Caps) (tapes : PublicTapes u v Row) (shared : Classes u v)
    (ends : Fin raw → Classes u v) : Log (NormRep u v) Row (Halt (u*v)) raw :=
  run (start raw caps tapes shared) (canonical ∘ ends)

theorem recorded_ids (raw : ℕ) (caps : Caps) (tapes : PublicTapes u v Row)
    (shared : Classes u v) (ends : Fin raw → Classes u v) :
    ((recorded raw caps tapes shared ends).retained.map Prod.fst).Nodup ∧
      (recorded raw caps tapes shared ends).retainedIDs ⊆ (recorded raw caps tapes shared ends).visited :=
  (run_ids (start raw caps tapes shared) (canonical ∘ ends)).2

theorem first_reached_clean {n : ℕ} (caps : Caps) (tapes : PublicTapes u v Row)
    (shared : Classes u v) (ends : Fin (n+1) → Classes u v) (row : Row)
    (sharedUnit : IsUnit ((canonical shared).norm : A u v)) (rooms : ∀ j,0<caps.visits j)
    (openLaunch : 0<caps.launches) (need : 0<caps.rows)
    (unit : IsUnit ((canonical (ends 0)).norm : A u v))
    (clean : CleanNorm (u*v) (canonical (ends 0)).norm)
    (safe : safeAlong (tapes.reports [] (canonical (ends 0))) printedOrder
      (initial (canonical (ends 0)).norm (canonicalPositive (ends 0))))
    (complete : ∀ state checked,tapes.descend [] (canonical (ends 0)) state checked = .completed row) :
    (0,row) ∈ (recorded (n+1) caps tapes shared ends).retained := by
  obtain ⟨next,success⟩ := clean_attempt_retained caps tapes [] zeroCounts (canonical (ends 0)) row
    unit clean rooms openLaunch safe complete
  unfold recorded start
  rw [if_pos sharedUnit,body,if_neg (by simpa only [zeroCounts,Nat.not_le] using need)]
  simp only [run,Function.comp_apply,success,keep,Option.toList_some,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.mem_cons,Prod.mk.injEq,true_and]
  exact Or.inl trivial

end MainPrivateStoppedDriver
