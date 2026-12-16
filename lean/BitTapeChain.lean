module

public import BitTapeStack

@[expose] public section

/-! Serial composition pays one transition to enter the next finite
controller. No tape moves at the switch. -/
namespace BitTape
variable {I Γ Q R : Type} [DecidableEq Q]

def chain (P : Rule I Γ Q) (done : Q) (D : Rule I Γ R) (start : R) :
    Rule I Γ (Q ⊕ R)
  | .inl q, v => if q = done then (.inr start,fun _ => .stay)
    else (.inl (P q v).1, (P q v).2)
  | .inr r, v => (.inr (D r v).1,(D r v).2)

variable {P : Rule I Γ Q} {D : Rule I Γ R} {done : Q} {start : R}
variable {q t : Q} {r z : R} {m s v : Store I Γ} {n k : ℕ}

theorem chain_stopped (done : Q) (P : Rule I Γ Q) (start : R) (h : Stopped D z) :
    Stopped (chain P done D start) (.inr z) := by
  intro x
  simp only [chain,h x]

theorem Runs.front (a : Runs P q m t s n) (hp : Stopped P done) (D : Rule I Γ R) (start : R) :
    Runs (chain P done D start) (.inl q) m (.inl t) s n := by
  induction a with
  | refl => exact .refl _ _
  | @single q m r s eq =>
    by_cases h : q = done
    · subst q
      have e : step P done m = (done,m) := by rw [step,hp]; rfl
      rw [e] at eq
      cases eq
      exact (Runs.refl _ _).mono (Nat.zero_le _)
    · apply Runs.single
      have a := congrArg (fun x : Q × Store I Γ => (Sum.inl (β:=R) x.1,x.2)) eq
      simpa only [step,chain,ite_eq_right h] using a
  | trans _ _ a b => exact a.trans b
  | mono _ h a => exact a.mono h

theorem Runs.back (a : Runs D r m z s n) (P : Rule I Γ Q) (done : Q) (start : R) :
    Runs (chain P done D start) (.inr r) m (.inr z) s n := by
  induction a with
  | refl => exact .refl _ _
  | single eq =>
    exact .single (congrArg (fun x : R × Store I Γ => (Sum.inr (α:=Q) x.1,x.2)) eq)
  | trans _ _ a b => exact a.trans b
  | mono _ h a => exact a.mono h

theorem Runs.follow (a : Runs P q m done s n) (hp : Stopped P done) (b : Runs D start s z v k) :
    Runs (chain P done D start) (.inl q) m (.inr z) v (n+1+k) := by
  have sw : Runs (chain P done D start) (.inl done) s (.inr start) s 1 :=
    .single (by simp only [step,chain,ite_true]; rfl)
  exact ((a.front hp D start).trans sw).trans (b.back P done start)

end BitTape
#print axioms BitTape.Runs.follow
