module

public import BitXCodeNat

@[expose] public section

/-! Canonical data representations at the deterministic evaluator boundary.
Products and lists use two links. A proof carries no information. -/
namespace BitXCode
universe u v
def RB : Rel Bool := fun b v => v = T.bit b
def RD (p : Prop) : Rel (Decidable p) := fun d v => v = T.bit (@decide p d)
def Erased (α : Sort u) : Rel α := fun _ v => v = .nil

variable {α : Type u} {β : Type v}

def RO (R : Rel α) : Rel (Option α)
  | none,t => t = .nil
  | some a,t => ∃ v, t = .pair v .nil ∧ R a v

def RL (R : Rel α) : Rel (List α)
  | [],t => t = .nil
  | x::xs,t => ∃ v w, t = .pair v w ∧ R x v ∧ RL R xs w

def RP (R : Rel α) (S : Rel β) : Rel (α × β) :=
  fun a t => ∃ v w, t = .pair v w ∧ R a.1 v ∧ S a.2 w

def RS (R : Rel α) (p : α → Prop) : Rel (Subtype p) := fun a t => R a.val t

def RF (n : ℕ) : Rel (Fin n) := fun a t => RN a.val t

theorem bool_bits (xs : List Bool) : RL RB xs (T.bits xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ⟨_,_,rfl,rfl,ih⟩

theorem bool_val (ρ : T) (b : Bool) :
    Realizes RB b (.literal (.bit b)) ρ := ⟨_,.literal,rfl⟩

theorem erased {γ : Sort u} (a : γ) (ρ : T) :
    Realizes (Erased γ) a (.literal .nil) ρ := ⟨_,.literal,rfl⟩

theorem empty_list (R : Rel α) (ρ : T) :
    Realizes (RL R) [] (.literal .nil) ρ := ⟨_,.literal,rfl⟩

def pairCode : T := .lam (.lam (.mk (.fst .outer) .arg))

theorem list_cons (R : Rel α) (ρ : T) :
    Realizes (Arrow R (fun _ => Arrow (RL R) (fun _ => RL R))) (@List.cons α)
      pairCode ρ := by
  apply Realizes.lam
  intro x a ha
  apply Realizes.lam
  intro xs b hb
  exact ⟨_,.mk (Eval.left .outer) .arg,_,_,rfl,ha,hb⟩

theorem prod_mk (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow R (fun _ => Arrow S (fun _ => RP R S))) (@Prod.mk α β)
      pairCode ρ := by
  apply Realizes.lam
  intro x a ha
  apply Realizes.lam
  intro y b hb
  exact ⟨_,.mk (Eval.left .outer) .arg,_,_,rfl,ha,hb⟩

theorem no_option (R : Rel α) (ρ : T) :
    Realizes (RO R) none (.literal .nil) ρ := ⟨_,.literal,rfl⟩

theorem some_option (R : Rel α) (ρ : T) :
    Realizes (Arrow R (fun _ => RO R)) (@Option.some α)
      (.lam (.mk .arg (.literal .nil))) ρ := by
  apply Realizes.lam
  intro x a ha
  exact ⟨_,.mk .arg .literal,_,rfl,ha⟩

theorem prod_left (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (RP R S) (fun _ => R)) (@Prod.fst α β) (.lam (.fst .arg)) ρ := by
  apply Realizes.lam
  rintro x _ ⟨a,b,rfl,ha,_⟩
  exact ⟨_,Eval.left .arg,ha⟩

theorem prod_right (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (RP R S) (fun _ => S)) (@Prod.snd α β) (.lam (.snd .arg)) ρ := by
  apply Realizes.lam
  rintro x _ ⟨a,b,rfl,_,hb⟩
  exact ⟨_,Eval.right .arg,hb⟩

end BitXCode
