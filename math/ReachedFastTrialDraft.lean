module

public import ReachedFastScalarDraft
public import FastEllipticBranch

@[expose] public section

/-! Reached elliptic triples and the first verified returned divisor. -/
noncomputable section
namespace ReachedFastTrialDraft

open ReachedProductMeanDraft ReachedFastScalarDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open FastEllipticBits GuardedCantorArithmetic

def finish {a : ℕ} (u v w : Option (Fin a)) : Option (Triple a) := do
  let A ← u
  let x ← v
  let y ← w
  pure (A,x,y)

def afterTwo (a b s : ℕ) (A : Fin a) (x : Option (Fin a)) :
    Reader (Option (Triple a)) :=
  match x with
  | none => .done none
  | some v => (draw a b s).bind fun w => .done (finish (some A) (some v) w)

def afterOne (a b s : ℕ) (u : Option (Fin a)) : Reader (Option (Triple a)) :=
  match u with
  | none => .done none
  | some A => (draw a b s).bind (afterTwo a b s A)

def tripleReader (a b s : ℕ) : Reader (Option (Triple a)) :=
  (draw a b s).bind (afterOne a b s)

theorem triple_mean (a b s : ℕ) (pay : Option (Triple a) → ℝ) :
    (tripleReader a b s).mean pay =
      avg (fun t : TripleTape (2^b) s => pay (triple a (2^b) s t)) := by
  let B := Blocks (2^b) s
  let scalarOut := scalar a (2^b) s
  have two (A : Fin a) (x : Option (Fin a)) :
      (afterTwo a b s A x).mean pay =
        avg (fun w : B => pay (finish (some A) x (scalarOut w))) := by
    cases x with
    | none =>
      change pay none = avg (fun _ : B => pay none)
      exact (avg_const B (pay none)).symm
    | some v =>
      simp only [afterTwo, mean_bind, mean]
      exact draw_mean a b s (fun w => pay (finish (some A) (some v) w))
  have one (u : Option (Fin a)) :
      (afterOne a b s u).mean pay =
        avg (fun vw : B × B => pay (finish u (scalarOut vw.1) (scalarOut vw.2))) := by
    cases u with
    | none =>
      change pay none = avg (fun _ : B × B => pay none)
      exact (avg_const (B × B) (pay none)).symm
    | some A =>
      rw [afterOne, mean_bind, draw_mean,
        avg_prod (fun v w => pay (finish (some A) (scalarOut v) (scalarOut w)))]
      simp_rw [two]
      rfl
  rw [tripleReader, mean_bind, draw_mean]
  simp_rw [one]
  exact (avg_prod (fun u (vw : B × B) =>
    pay (finish (scalarOut u) (scalarOut vw.1) (scalarOut vw.2)))).symm

local instance properDec (a d : ℕ) : Decidable (proper a d) :=
  inferInstanceAs (Decidable (1<d ∧ d<a ∧ d∣a))

def checked {a : ℕ} {T : Type*} (r : Result T) : Option (SmallFactorBranch.Divisor a) :=
  match r with
  | .factor d => if h : proper a d then some ⟨d,h⟩ else none
  | _ => none

theorem checked_value {a : ℕ} {T : Type*} (r : Result T) :
    (checked (a:=a) r).map Subtype.val = FastEllipticBranch.verify a r := by
  cases r with
  | ok x => rfl
  | invalid => rfl
  | factor d => by_cases h : proper a d <;> simp [checked, FastEllipticBranch.verify, h]

def trialResult {a : ℕ} [NeZero a] (test : ℕ → Bool) (y w : ℕ)
    (z : Option (Triple a)) : Option (SmallFactorBranch.Divisor a) :=
  checked (a:=a) (match z with
    | none => .invalid
    | some t => GuardedEllipticStreaming.trialStream test y w (drawEquiv a t))

def trialReader (a : ℕ) [NeZero a] (test : ℕ → Bool) (y w s : ℕ) :
    Reader (Option (SmallFactorBranch.Divisor a)) :=
  (tripleReader a a.size s).bind fun z => .done (trialResult test y w z)

def trialBook (a : ℕ) [NeZero a] (test : ℕ → Bool) (y w s : ℕ) :
    TripleTape (2^a.size) s → Option (SmallFactorBranch.Divisor a) :=
  fun t => checked (a:=a) (run (a:=a) test y w (2^a.size) s t)

theorem trial_mean (a : ℕ) [NeZero a] (test : ℕ → Bool) (y w s : ℕ)
    (pay : Option (SmallFactorBranch.Divisor a) → ℝ) :
    (trialReader a test y w s).mean pay = avg (fun t => pay (trialBook a test y w s t)) := by
  simp only [trialReader, mean_bind, mean]
  exact triple_mean a a.size s (fun z => pay (trialResult test y w z))

def firstReader {α : Type*} (r : Reader (Option α)) : ℕ → Reader (Option α)
  | 0 => .done none
  | h+1 => r.bind fun t => match t with
    | none => firstReader r h
    | some d => .done (some d)

theorem first_mean {A α : Type*} [Fintype A] [Nonempty A]
    (r : Reader (Option α)) (test : A → Option α)
    (law : ∀ pay : Option α → ℝ, r.mean pay = avg (fun t => pay (test t)))
    (h : ℕ) (pay : Option α → ℝ) :
    (firstReader r h).mean pay =
      avg (fun t : Fin h → A => pay (SmallFactorBranch.first test h t)) := by
  induction h with
  | zero => simp only [firstReader, SmallFactorBranch.first, mean, avg_const]
  | succ h ih =>
    let arm (a : A) (t : Fin h → A) :=
      match test a with
      | none => SmallFactorBranch.first test h t
      | some d => some d
    have conditional (a : A) :
        (match test a with
          | none => firstReader r h
          | some d => Reader.done (some d)).mean pay =
        avg (fun t => pay (arm a t)) := by
      cases ht : test a with
      | none => simpa only [arm, ht] using ih
      | some d => simp only [arm, ht, mean, avg_const]
    rw [firstReader, mean_bind, law]
    simp_rw [conditional]
    calc
      _ = avg (fun z : A × (Fin h → A) => pay (arm z.1 z.2)) :=
        (avg_prod (fun a t => pay (arm a t))).symm
      _ = _ := by
        let e := (LiteralClassVector.separate h A).symm
        have same (z : A × (Fin h → A)) :
            arm z.1 z.2 = SmallFactorBranch.first test (h+1) (e z) := by
          cases ht : test z.1 <;>
            simp [arm, SmallFactorBranch.first, e, LiteralClassVector.separate, LiteralClassVector.pack, ht]
        simp_rw [same]
        exact avg_equiv e (fun t => pay (SmallFactorBranch.first test (h+1) t))

theorem first_value (a : ℕ) [NeZero a] (test : ℕ → Bool) (y w s h : ℕ)
    (t : FastEllipticBranch.BranchTape a s h) :
    (SmallFactorBranch.first (trialBook a test y w s) h t).map Subtype.val =
      FastEllipticBranch.attempts a test y w s h t := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [SmallFactorBranch.first, FastEllipticBranch.attempts, FastEllipticBranch.firstReturn]
    have eq := checked_value (a:=a) (run (a:=a) test y w (2^a.size) s (t 0))
    change (trialBook a test y w s (t 0)).map Subtype.val =
      FastEllipticBranch.verify a (run (a:=a) test y w (2^a.size) s (t 0)) at eq
    rw [← eq]
    cases trialBook a test y w s (t 0) with
    | none => exact ih (fun i => t i.succ)
    | some d => rfl

end ReachedFastTrialDraft

set_option linter.hashCommand false in
#print axioms ReachedFastTrialDraft.trial_mean
set_option linter.hashCommand false in
#print axioms ReachedFastTrialDraft.first_value
