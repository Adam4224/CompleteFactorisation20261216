module

public import BitYCost

@[expose] public section

/-! A sound bounded evaluator for discharging small straight-line wrappers.
The budget bounds nesting depth. The result records the complete visit count. -/
namespace BitYPre

open BitXCode BitXHeap.Tree BitYCost

def tagIndex : T → ℕ
  | .nil => 0
  | .pair .nil t => tagIndex t + 1
  | .pair (.pair _ _) _ => 8

private theorem tagIndex_eq {t : T} {i : ℕ} (hi : i<8) (h : tagIndex t=i) : t=.tag i := by
  induction t generalizing i with
  | nil => cases h; rfl
  | pair a b _ ih =>
    cases a with
    | pair _ _ => change 8=i at h; omega
    | nil =>
      change tagIndex b+1=i at h
      rw [← h]
      exact congrArg (T.pair .nil) (ih (by omega) rfl)

def stepEval (run : T → T → Option (T×ℕ)) (l : ℕ) (args ρ : T) : Option (T×ℕ) := 
    let go := fun e => run e ρ
    match l with
    | 0 => pure (args,1)
    | 1 => if let .nil := args then pure (ρ,1) else none
    | 2 => do
      let (v,i) ← go args
      pure (v.left,i+1)
    | 3 => do
      let (v,i) ← go args
      pure (v.right,i+1)
    | 4 => do
      let .pair a b := args | none
      let (x,i) ← go a
      let (y,j) ← go b
      pure (.pair x y,i+j+1)
    | 5 => do
      let .pair c (.pair a b) := args | none
      let (z,i) ← go c
      let (v,j) ← go (if let .nil := z then a else b)
      pure (v,i+j+1)
    | 6 => pure (.pair args ρ,1)
    | 7 => do
      let .pair f a := args | none
      let (cl,i) ← go f
      let .pair body _ := cl | none
      let (x,j) ← go a
      let (v,k) ← run body (.pair x cl)
      pure (v,i+j+k+1)
    | _ => none

def smallEval : ℕ → T → T → Option (T×ℕ)
  | 0,_,_ => none
  | _+1,.nil,_ => none
  | fuel+1,.pair l a,ρ => stepEval (smallEval fuel) (tagIndex l) a ρ

private theorem stepEval_counted {run : T → T → Option (T×ℕ)} {label arg ρ y : T} {l i : ℕ}
    (ih : ∀ {p ρ y i}, run p ρ = some (y,i) → Counted p ρ y i)
    (tag : tagIndex label = l) (h : stepEval run l arg ρ = some (y,i)) :
    Counted (.pair label arg) ρ y i := by
      match l with
      | 0 => cases h; rw [tagIndex_eq (by decide) tag]; exact .literal
      | 1 =>
        cases arg with
        | nil => cases h; rw [tagIndex_eq (by decide) tag]; exact .env
        | pair _ _ => cases h
      | 2 =>
        cases ea : run arg ρ with
        | none => simp [stepEval,ea] at h
        | some r =>
          rcases r with ⟨x,j⟩
          simp [stepEval,ea] at h
          obtain ⟨rfl,rfl⟩ := h
          rw [tagIndex_eq (by decide) tag]
          exact .fst (ih ea)
      | 3 =>
        cases ea : run arg ρ with
        | none => simp [stepEval,ea] at h
        | some r =>
          rcases r with ⟨x,j⟩
          simp [stepEval,ea] at h
          obtain ⟨rfl,rfl⟩ := h
          rw [tagIndex_eq (by decide) tag]
          exact .snd (ih ea)
      | 4 =>
        cases arg with
        | nil => cases h
        | pair a b =>
          cases ea : run a ρ with
          | none => simp [stepEval,ea] at h
          | some x =>
            cases eb : run b ρ with
            | none => rcases x with ⟨_,_⟩; simp [stepEval,ea,eb] at h
            | some y =>
              rcases x with ⟨x,j⟩
              rcases y with ⟨y,k⟩
              simp [stepEval,ea,eb] at h
              obtain ⟨rfl,rfl⟩ := h
              rw [tagIndex_eq (by decide) tag]
              exact .mk (ih ea) (ih eb)
      | 5 =>
        cases arg with
        | nil => cases h
        | pair p q =>
          cases q with
          | nil => cases h
          | pair a b =>
            cases ep : run p ρ with
            | none => simp [stepEval,ep] at h
            | some t =>
              rcases t with ⟨t,j⟩
              rw [tagIndex_eq (by decide) tag]
              cases t with
              | nil =>
                cases ea : run a ρ with
                | none => simp [stepEval,ep,ea] at h
                | some r =>
                  rcases r with ⟨x,k⟩
                  simp [stepEval,ep,ea] at h
                  obtain ⟨rfl,rfl⟩ := h
                  exact .no (ih ep) (ih ea)
              | pair x y =>
                cases eb : run b ρ with
                | none => simp [stepEval,ep,eb] at h
                | some r =>
                  rcases r with ⟨v,k⟩
                  simp [stepEval,ep,eb] at h
                  obtain ⟨rfl,rfl⟩ := h
                  exact .yes (ih ep) (ih eb)
      | 6 => cases h; rw [tagIndex_eq (by decide) tag]; exact .lam
      | 7 =>
        cases arg with
        | nil => cases h
        | pair f a =>
          cases ef : run f ρ with
          | none => simp [stepEval,ef] at h
          | some t =>
            rcases t with ⟨t,j⟩
            cases t with
            | nil => simp [stepEval,ef] at h
            | pair body cap =>
              cases ea : run a ρ with
              | none => simp [stepEval,ef,ea] at h
              | some x =>
                rcases x with ⟨x,k⟩
                cases eb : run body (.pair x (.pair body cap)) with
                | none => simp [stepEval,ef,ea,eb] at h
                | some r =>
                  rcases r with ⟨v,c⟩
                  simp [stepEval,ef,ea,eb] at h
                  obtain ⟨rfl,rfl⟩ := h
                  rw [tagIndex_eq (by decide) tag]
                  exact .app (ih ef) (ih ea) (ih eb)
      | m+8 => cases h

theorem smallEval_counted {fuel : ℕ} {p ρ y : T} {i : ℕ} (h : smallEval fuel p ρ=some (y,i)) :
    Counted p ρ y i := by
  induction fuel generalizing p ρ y i with
  | zero => cases h
  | succ n ih =>
    cases p with
    | nil => cases h
    | pair label arg => exact stepEval_counted ih rfl h

theorem replace_one_literal {f p ρ x y : T} {i j : ℕ}
    (pre : Within p ρ x i) (closed : Counted (.app f (.literal x)) ρ y j) :
    Within (.app f p) ρ y (i+j) := by
  cases closed with
  | app left arg run =>
    cases arg
    exact (Within.app (exact_cost left) pre (exact_cost run)).mono (by omega)

theorem replace_two_literals {f p q ρ x y z : T} {i j k : ℕ}
    (a : Within p ρ x i) (b : Within q ρ y j)
    (closed : Counted (.app (.app f (.literal x)) (.literal y)) ρ z k) :
    Within (.app (.app f p) q) ρ z (i+j+k) := by
  cases closed with
  | app left arg run =>
    cases arg
    exact (Within.app (replace_one_literal a left) b (exact_cost run)).mono (by omega)

end BitYPre
