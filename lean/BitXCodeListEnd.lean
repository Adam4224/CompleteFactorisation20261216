module

public import BitXData

@[expose] public section

/-! A last-element search reuses the final singleton as its optional
result. Append allocates a fresh spine for the first operand only. -/
namespace BitXCode
set_option autoImplicit false
universe u
variable {α : Type u}

def lastCellBody : T := .branch (.snd .arg) .arg (.app .self (.snd .arg))

theorem lastCell_eval {R : Rel α} {xs : List α} {x : T}
    (hx : RL R xs x) (cap : T) :
    ∃ y, Eval lastCellBody (.pair x (.pair lastCellBody cap)) y ∧ RO R xs.getLast? y := by
  induction xs generalizing x with
  | nil =>
    change x = .nil at hx
    subst x
    exact ⟨_,.no (.snd .arg) .arg,rfl⟩
  | cons a xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    cases xs with
    | nil =>
      change t = .nil at ht
      subst t
      exact ⟨_,.no (Eval.right .arg) .arg,u,rfl,hu⟩
    | cons b bs =>
      obtain ⟨y,ey,hy⟩ := ih ht
      obtain ⟨v,w,rfl,_,_⟩ := ht
      exact ⟨y,.yes (Eval.right .arg) (.app .self (Eval.right .arg) ey),hy⟩

theorem list_getLast? (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => RO R)) (@List.getLast? α) (.lam lastCellBody) ρ := by
  apply Realizes.lam
  intro xs x hx
  exact lastCell_eval hx _

theorem list_getLast (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun xs => Arrow (Erased (xs ≠ [])) (fun _ => R)))
      (@List.getLast α) (.lam (.lam (.fst (.app (.lam lastCellBody) (.fst .outer))))) ρ := by
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  intro h _ _
  obtain ⟨y,ey,hy⟩ := lastCell_eval hx _
  rw [List.getLast?_eq_some_getLast h] at hy
  obtain ⟨v,rfl,hv⟩ := hy
  exact ⟨v,Eval.left (.app .lam (Eval.left .outer) ey),hv⟩

def listAppendBody : T :=
  let xs := T.fst .arg
  let ys := T.snd .arg
  .branch xs ys (.mk (.fst xs) (.app .self (.mk (.snd xs) ys)))

theorem listAppend_eval {R : Rel α} {xs ys : List α} {x y : T} (hx : RL R xs x)
    (hy : RL R ys y) (cap : T) :
    ∃ z, Eval listAppendBody (.pair (.pair x y) (.pair listAppendBody cap)) z ∧
      RL R (xs ++ ys) z := by
  induction xs generalizing x with
  | nil =>
    change x = .nil at hx
    subst x
    exact ⟨y,.no (Eval.left .arg) (Eval.right .arg),hy⟩
  | cons a xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    obtain ⟨v,ev,hv⟩ := ih ht
    exact ⟨_,.yes (Eval.left .arg) (.mk (Eval.left (Eval.left .arg))
      (.app .self (.mk (Eval.right (Eval.left .arg)) (Eval.right .arg)) ev)),u,v,rfl,hu,hv⟩

theorem list_append (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => Arrow (RL R) (fun _ => RL R))) (@List.append α)
      (.lam (.lam (.app (.lam listAppendBody) (.mk (.fst .outer) .arg)))) ρ := by
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  intro ys y hy
  obtain ⟨z,ez,hz⟩ := listAppend_eval hx hy _
  exact ⟨z,.app .lam (.mk (Eval.left .outer) .arg) ez,hz⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.list_getLast
set_option linter.hashCommand false in
#print axioms BitXCode.list_append
