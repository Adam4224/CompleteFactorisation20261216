module

public import BitXBelow

@[expose] public section

/-! Cheap case analysis and selective evaluation of pure branches.
Only the selected expression is evaluated by the interpreter. -/
namespace BitYChoices
open BitXCode
universe u v

theorem choose {α : Sort u} (R : Rel α) (p : Prop) (d : Decidable p)
    (x y : α) (test yes no ρ : T) (hd : Realizes (RD p) d test ρ)
    (hx : Realizes R x yes ρ) (hy : Realizes R y no ρ) :
    Realizes R (@ite α p d x y) (.branch test no yes) ρ := by
  obtain ⟨_,ev,rfl⟩ := hd
  cases d with
  | isTrue h =>
    obtain ⟨v,run,r⟩ := hx
    exact ⟨v,.yes ev run,r⟩
  | isFalse h =>
    obtain ⟨v,run,r⟩ := hy
    exact ⟨v,.no ev run,r⟩

theorem boolean {α : Sort u} (R : Rel α) (b : Bool) (x y : α)
    (test yes no ρ : T) (hb : Realizes RB b test ρ)
    (hx : Realizes R x yes ρ) (hy : Realizes R y no ρ) :
    Realizes R (cond b x y) (.branch test no yes) ρ := by
  obtain ⟨_,ev,rfl⟩ := hb
  cases b with
  | true =>
    obtain ⟨v,run,r⟩ := hx
    exact ⟨v,.yes ev run,r⟩
  | false =>
    obtain ⟨v,run,r⟩ := hy
    exact ⟨v,.no ev run,r⟩

def item : T := .fst (.snd (.snd .outer))
def natCases : T := .lam (.lam (.lam
  (.branch item (.fst .outer) (.app .arg (.app predCode item)))))

def listCases : T := .lam (.lam (.lam
  (.branch item (.fst .outer) (.app (.app .arg (.fst item)) (.snd item)))))

theorem number {M : ℕ → Sort u} (Q : ∀ i, Rel (M i)) (ρ : T) :
    Realizes (Arrow RN (fun i => Arrow (Q 0) (fun _ =>
      Arrow (Arrow RN (fun j => Q (j+1))) (fun _ => Q i))))
      (@Nat.casesOn M) natCases ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro z a ha
  apply Realizes.lam
  intro f v hv
  cases n with
  | zero =>
    refine ⟨a,?_,ha⟩
    rw [num_zero]
    exact .no (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer)
  | succ n =>
    obtain ⟨y,ev,hy⟩ := hv n (num n) rfl
    exact ⟨_,Eval.positive (Eval.left (Eval.right (Eval.right .outer)))
      (Nat.succ_pos n) (ev.run .arg
        (pred_eval (n:=n+1) (Eval.left (Eval.right (Eval.right .outer))))),hy⟩

theorem list {A : Type v} (R : Rel A) {M : List A → Sort u} (Q : ∀ a, Rel (M a)) (ρ : T) :
    Realizes (Arrow (RL R) (fun xs => Arrow (Q []) (fun _ =>
      Arrow (Arrow R (fun a => Arrow (RL R) (fun as => Q (a::as)))) (fun _ => Q xs))))
      (@List.casesOn A M) listCases ρ := by
  apply Realizes.lam
  intro xs l hl
  apply Realizes.lam
  intro z a ha
  apply Realizes.lam
  intro f v hv
  cases xs with
  | nil =>
    change l = .nil at hl
    subst l
    exact ⟨a,.no (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer),ha⟩
  | cons b bs =>
    obtain ⟨x,t,rfl,hx,ht⟩ := hl
    obtain ⟨g,eg,hg⟩ := hv b x hx
    obtain ⟨y,ey,hy⟩ := hg bs t ht
    exact ⟨y,.yes (Eval.left (Eval.right (Eval.right .outer)))
      (ey.run (eg.run .arg (Eval.left (Eval.left (Eval.right (Eval.right .outer)))))
        (Eval.right (Eval.left (Eval.right (Eval.right .outer))))),hy⟩

end BitYChoices

#print axioms BitYChoices.choose
#print axioms BitYChoices.number
#print axioms BitYChoices.list
