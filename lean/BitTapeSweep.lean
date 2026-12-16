module

public import BitTapeLink

@[expose] public section

/-! Reclaim all but a fixed selection of live tapes in parallel.
The space bound for the sweep follows directly from execution, even
when an early exit leaves an arbitrary collection of temporary words. -/
namespace BitTape
variable {I Q : Type}

theorem Runs.length {P : Rule I Cell Q} {q r : Q} {m s : Store I Cell} {n : ℕ}
    (h : Runs P q m r s n) (i : I) : (s i).length ≤ (m i).length + n := by
  induction h with
  | refl => exact le_rfl
  | @single q m r s eq =>
    have e := congrArg (fun v => v.2 i) eq
    change ((P q (peek m)).2 i).act (m i) = s i at e
    rw [←e]
    cases (P q (peek m)).2 i <;> simp [Cmd.act]
    omega
  | trans _ _ a b => omega
  | mono _ e a => omega

theorem Block.Exec.length {P : Block I} {m s : Store I Cell} {n : ℕ}
    (h : P.Exec m s n) (i : I) : (s i).length ≤ (m i).length + n :=
  Runs.length h (.inl i)

namespace Sweep
variable (keep : I → Bool)
def retain (m : Store I Cell) : Store I Cell := fun i => if keep i then m i else []
def sweep (m : Store I Cell) : Store I Cell := fun i => if keep i then m i else (m i).tail
def clear (v : View I Cell) := ∀ i, keep i = false → v i = none

variable [Fintype I]
def rule : Rule I Cell Bool
  | true,_ => (true,fun _ => .stay)
  | false,h =>
    if ∀ i, keep i = false → h i = none then (true,fun _ => .stay)
    else (false,fun i => if keep i then .stay else .pop)

theorem stop : Stopped (rule keep) true := fun _ => rfl

theorem end_run (m : Store I Cell) (h : clear keep (peek m)) :
    Runs (rule keep) false m true (retain keep m) 1 := by
  apply Runs.one
  · simp only [rule,ite_eq_left (show ∀ i, keep i=false → peek m i=none from h)]
  · intro i
    simp only [rule,ite_eq_left (show ∀ i, keep i=false → peek m i=none from h),Cmd.act,retain]
    cases e : keep i with
    | true => rfl
    | false => simpa [peek] using h i e

theorem run (m : Store I Cell) (n : ℕ) (le : ∀ i,keep i=false → (m i).length ≤ n) :
    Runs (rule keep) false m true (retain keep m) (n+1) := by
  induction n generalizing m with
  | zero =>
    apply end_run
    intro i h
    have z : m i=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (le i h))
    simp [peek,z]
  | succ n ih =>
    by_cases h : ∀ i, keep i=false → peek m i=none
    · exact (end_run keep m h).mono (by omega)
    have a : Runs (rule keep) false m false (sweep keep m) 1 := by
      apply Runs.one
      · simp only [rule,ite_eq_right h]
      · intro i; cases e : keep i <;> simp only [rule,ite_eq_right h,e,sweep] <;> rfl
    have t := ih (sweep keep m) (by
      intro i e
      have := le i e
      simp [sweep,e]
      omega)
    have eq : retain keep (sweep keep m) = retain keep m := by
      funext i; cases e : keep i <;> simp [retain,sweep,e]
    rw [eq] at t
    exact (a.trans t).mono (by omega)

def identity (I : Type) : Link I I where
  toSlot := some
  fromSlot := some
  forward := by intro i j h; cases h; rfl
  backward := by intro i j h; cases h; rfl

def program : Block I := (identity I).call (rule keep) false true (stop keep)

theorem exec (m : Store I Cell) (n : ℕ) (le : ∀ i,keep i=false → (m i).length ≤ n) :
    (program keep).Exec m (retain keep m) (n+1) :=
  (identity I).invoke (stop keep) (run keep m n le)
    (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)

end Sweep

theorem Block.Exec.sweep [Fintype I] {P : Block I} {m s t : Store I Cell} {n b : ℕ}
    (h : P.Exec m s n) (keep : I → Bool)
    (le : ∀ i,keep i=false → (m i).length ≤ b) (eq : Sweep.retain keep s=t) :
    (P.seq (Sweep.program keep)).Exec m t (2*n+b+2) := by
  have r := Sweep.exec keep s (b+n) (fun i e => (h.length i).trans (Nat.add_le_add_right (le i e) _))
  rw [eq] at r
  exact (h.seq r).mono (by omega)

end BitTape
#print axioms BitTape.Block.Exec.sweep
