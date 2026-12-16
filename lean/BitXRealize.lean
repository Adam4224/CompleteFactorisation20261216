module

public import BitXCode

@[expose] public section

/-! Logical relation for binary-tree evaluation. This module lets the
compiler compose closed routines without relying on a native evaluator. -/
namespace BitXCode

abbrev Rel (α : Sort _) := α → T → Prop

def Apply (f a b : T) : Prop :=
  ∃ body cap, f = .pair body cap ∧ Eval body (.pair a f) b

def Realizes {α : Sort _} (R : Rel α) (x : α) (code ρ : T) : Prop :=
  ∃ v, Eval code ρ v ∧ R x v

def Arrow {α : Sort _} {β : α → Sort _} (R : Rel α) (S : ∀ a, Rel (β a)) :
    Rel (∀ a, β a) :=
  fun f v => ∀ a x, R a x → ∃ y, Apply v x y ∧ S a (f a) y

variable {α : Sort _} {β : α → Sort _} {R : Rel α} {S : ∀ a, Rel (β a)}
  {f : ∀ a, β a} {a : α} {ρ c d : T}

theorem Apply.run {v w x : T} (h : Apply v w x) (l : Eval c ρ v) (r : Eval d ρ w) :
    Eval (.app c d) ρ x := by
  rcases h with ⟨b,t,rfl,h⟩
  exact .app l r h

theorem Realizes.app (hf : Realizes (Arrow R S) f c ρ)
    (ha : Realizes R a d ρ) : Realizes (S a) (f a) (.app c d) ρ := by
  obtain ⟨v,hv,rv⟩ := hf
  obtain ⟨x,hx,rx⟩ := ha
  obtain ⟨y,hy,ry⟩ := rv a x rx
  exact ⟨y,hy.run hv hx,ry⟩

theorem Realizes.lam (h : ∀ a x, R a x →
    Realizes (S a) (f a) c (.pair x (.pair c ρ))) :
    Realizes (Arrow R S) f (.lam c) ρ := by
  refine ⟨_,.lam,?_⟩
  intro a x rx
  obtain ⟨y,eval,rel⟩ := h a x rx
  exact ⟨y,⟨c,ρ,rfl,eval⟩,rel⟩

theorem Realizes.of_eval {v : T} (e : Eval c ρ v) (h : R a v) :
    Realizes R a c ρ := ⟨_,e,h⟩

/-- In the extended environment the previous frame is reached through
the closure. Every variable access compiles to a fixed path of projections. -/
def index : ℕ → T
  | 0 => .arg
  | i+1 => .fst ((fun t : T => T.snd (T.snd t))^[i+1] T.env)

theorem lookup_frame (n : ℕ) (x : T) {env : T}
    (h : ((fun t : T => T.right (T.right t))^[n] env).left = x) :
    Eval (index n) env x := by
  have reach : Eval ((fun t : T => T.snd (T.snd t))^[n] T.env) env
      ((fun t : T => T.right (T.right t))^[n] env) := by
    clear h
    induction n with
    | zero => exact .env
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact .snd (.snd ih)
  subst x
  cases n <;> exact .fst reach

end BitXCode
