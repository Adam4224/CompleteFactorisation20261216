module

public import BitEpochCostCutoff

@[expose] public section

/-! Unit-cost body of X. A path stops only at an actual halt (including
a negative answer). The finite supervisor may instead stop between two
instructions. Its replay lemma records the actual open bits on both exits. -/

namespace BitXStop
open BitEpochCostCutoff

variable {σ α : Type} {step : σ → Instruction σ α}

/-- No surcharge in instruction units. The bit price is applied separately. -/
def UnitBody (step : σ → Instruction σ α) : Prop :=
  ∀ s, match step s with
    | .halt _ => True
    | .work e _ | .fair e _ _ => e = 0

/-- Complete runs, in actual machine states. The trace is ghost data,
with one entry for each instruction, recording exactly its optional draw. -/
inductive Path (step : σ → Instruction σ α) :
    σ → List (Option Bool) → Option α → Prop where
  | halt {s a} (eq : step s = .halt a) : Path step s [] a
  | work {s t tr a} (eq : step s = .work 0 t) (tail : Path step t tr a) :
      Path step s (none :: tr) a
  | fair {s l r tr a} (b : Bool) (eq : step s = .fair 0 l r)
      (tail : Path step (if b then r else l) tr a) : Path step s (some b :: tr) a

def coins (tr : List (Option Bool)) : List Bool := tr.filterMap id

def bill (step : σ → Instruction σ α) (s : σ) (f : ℕ) (w : List Bool) :=
  run step f f s w

def suffix (step : σ → Instruction σ α) (s : σ) (f : ℕ) (w : List Bool) :=
  w.drop (bill step s f w).draws

variable {s : σ} {tr : List (Option Bool)} {a : Option α}

theorem coins_le (tr : List (Option Bool)) : (coins tr).length ≤ tr.length :=
  List.length_filterMap_le _ _

theorem Path.cut (h : Path step s tr a) (f : ℕ) (z : List Bool) :
    bill step s f (coins (tr.take f) ++ z) =
      ⟨min f tr.length, (coins (tr.take f)).length, if tr.length ≤ f then a else none⟩ := by
  unfold bill
  induction h generalizing f with
  | halt eq => cases f <;> simp [run,eq,coins]
  | @work s t tr a eq tail ih =>
    cases f with
    | zero => simp [run,eq,coins]
    | succ f =>
      simp only [List.take_succ_cons, show ∀ xs, coins (none :: xs) = coins xs from fun _ => rfl,
        run,eq, Nat.zero_add, Nat.succ_sub_one, Nat.succ_le_succ_iff,
        Nat.zero_le, ite_true, List.length_cons]
      rw [ih f]
      simp [Nat.succ_min_succ, Nat.add_comm]
  | @fair s l r tr a b eq tail ih =>
    cases f with
    | zero => simp [run,eq,coins]
    | succ f =>
      simp only [List.take_succ_cons, show ∀ xs, coins (some b :: xs) = b :: coins xs from fun _ => rfl,
        List.cons_append, run,eq, Nat.zero_add, Nat.succ_sub_one, Nat.succ_le_succ_iff,
        Nat.zero_le, ite_true, List.length_cons]
      rw [ih f]
      simp [Nat.succ_min_succ, Nat.add_comm]

theorem Path.opened (h : Path step s tr a) (f : ℕ) (z : List Bool) :
    suffix step s f (coins (tr.take f) ++ z) = z := by
  simp [suffix,h.cut]

theorem Path.same_word (h : Path step s tr a) (f : ℕ) (z : List Bool) :
    bill step s f (coins tr ++ z) =
      ⟨min f tr.length, (coins (tr.take f)).length, if tr.length ≤ f then a else none⟩ ∧
    suffix step s f (coins tr ++ z) = coins (tr.drop f) ++ z := by
  have join : coins (tr.take f) ++ (coins (tr.drop f) ++ z) = coins tr ++ z := by
    rw [← List.append_assoc]
    simp [coins, ← List.filterMap_append]
  rw [← join]
  exact ⟨h.cut _ _,h.opened _ _⟩

theorem Path.complete (h : Path step s tr a) (z : List Bool) :
    bill step s tr.length (coins tr ++ z) = ⟨tr.length, (coins tr).length,a⟩ ∧
    suffix step s tr.length (coins tr ++ z) = z := by
  simpa [coins] using h.same_word tr.length z

open FairStoppedSuffix

/-- A proof-side reader for the actual bounded supervisor, carrying its
whole bill as observable data. In particular a timeout is an observed exit. -/
def stopped (step : σ → Instruction σ α) : ℕ → σ → Reader (Bill α)
  | 0, q => .done ⟨0,0,match step q with | .halt v => v | _ => none⟩
  | f+1, q => match step q with
    | .halt v => .done ⟨0,0,v⟩
    | .work _ t => (stopped step f t).bind fun b => .done ⟨1+b.paid,b.draws,b.result⟩
    | .fair _ l r => .draw
        ((stopped step f l).bind fun b => .done ⟨1+b.paid,1+b.draws,b.result⟩)
        ((stopped step f r).bind fun b => .done ⟨1+b.paid,1+b.draws,b.result⟩)

private theorem depth_map {β γ : Type} (r : Reader β) (f : β → γ) :
    (r.bind fun b => .done (f b)).depth = r.depth := by
  induction r <;> simp_all [Reader.bind, Reader.depth]

theorem stopped_depth (step : σ → Instruction σ α) (f : ℕ) (s : σ) :
    (stopped step f s).depth ≤ f := by
  induction f generalizing s with
  | zero => simp [stopped,Reader.depth]
  | succ f ih =>
    cases eq : step s with
    | halt => simp [stopped,eq,Reader.depth]
    | work e t =>
      simp only [stopped,eq,depth_map]
      exact Nat.le_succ_of_le (ih t)
    | fair e l r =>
      simp only [stopped,eq,Reader.depth,depth_map]
      exact Nat.succ_le_succ (max_le (ih l) (ih r))

theorem stopped_read (body : UnitBody step) (s : σ) (f : ℕ) (w : List Bool)
    (room : f ≤ w.length) :
    (stopped step f s).read w = some (bill step s f w,suffix step s f w) := by
  unfold suffix bill
  induction f generalizing s w with
  | zero => cases eq : step s <;> simp [run,stopped,eq,Reader.read]
  | succ f ih =>
    have he := body s
    cases eq : step s with
    | halt => simp [run,stopped,eq,Reader.read]
    | work e t =>
      simp only [eq] at he
      subst e
      simp [stopped,eq,Reader.execute_bind,ih t w (by omega),Reader.read,run]
    | fair e l r =>
      simp only [eq] at he
      subst e
      cases w with
      | nil => simp at room
      | cons b w =>
        have hw : f ≤ w.length := Nat.le_of_succ_le_succ room
        cases b <;>
          simp [stopped,eq,Reader.execute_bind,Reader.read,run,ih l w hw, ih r w hw,
            Nat.add_comm 1]

/-- Test the unused bits after any exit, jointly with the exact transcript
of paid work, number of draws and answer. This includes interrupted paths. -/
theorem fresh (body : UnitBody step) (s : σ) (f n : ℕ)
    (pay : Bill α → List Bool → ℝ) :
    Reader.uniform (f+n) (fun w => pay (bill step s f w) ((suffix step s f w).take n)) =
      (stopped step f s).mean (fun b => Reader.uniform n (pay b)) := by
  rw [← Reader.uniform_suffix _ f n (stopped_depth step f s) pay]
  suffices h : ∀ (m : ℕ) (p q : List Bool → ℝ), (∀ w, w.length = m → p w = q w) →
      Reader.uniform m p = Reader.uniform m q by
    apply h
    intro w len
    rw [stopped_read body s f w (by omega)]
  intro m
  induction m with
  | zero => exact fun p q h => h [] rfl
  | succ m ih =>
    intro p q h
    simp only [Reader.uniform]
    rw [ih (fun w => p (false::w)) (fun w => q (false::w)) (fun w hw => h _ (by simp [hw])),
      ih (fun w => p (true::w)) (fun w => q (true::w)) (fun w hw => h _ (by simp [hw]))]

end BitXStop

#print axioms BitXStop.fresh

#print axioms BitXStop.Path.same_word
