module

public import BitTapeDraw

@[expose] public section

/-! Sequencing preserves exact chronological draw traces. -/
namespace BitTape.Draw
variable {I Γ Q R : Type} [DecidableEq Q]

def relabel (f : Q → R) (z : Bool × (Bool → Q × (I → Cmd Γ))) :=
  (z.1,fun b => (f (z.2 b).1,(z.2 b).2))

def chain (P : Rule I Γ Q) (done : Q) (D : Rule I Γ R) (start : R) :
    Rule I Γ (Q ⊕ R)
  | .inl q,v => if q=done then idle (.inr start) else relabel Sum.inl (P q v)
  | .inr r,v => relabel Sum.inr (D r v)

variable {P : Rule I Γ Q} {D : Rule I Γ R} {done : Q} {start : R}
variable {q t : Q} {r z : R} {m s v : Store I Γ} {n k : ℕ} {xs ys : List Bool}

theorem chain_stopped (done : Q) (P : Rule I Γ Q) (start : R) (h : Stopped D z) :
    Stopped (chain P done D start) (.inr z) := by
  intro x
  rw [chain,h]
  rfl

theorem Runs.front (a : Runs P q m t s xs n) (hp : Stopped P done)
    (D : Rule I Γ R) (start : R) :
    Runs (chain P done D start) (.inl q) m (.inl t) s xs n := by
  induction a with
  | refl => exact .refl _ _
  | @single q m r s bs b eq =>
    by_cases h : q = done
    · subst q
      have e : step P done m b = (done,m,[]) := by rw [step,hp]; rfl
      rw [e] at eq
      cases eq
      exact (Runs.refl _ _).mono (Nat.zero_le _)
    · apply Runs.single b
      have a := congrArg (fun x : Q × Store I Γ × List Bool => (Sum.inl (β:=R) x.1,x.2)) eq
      simpa only [step,chain,ite_eq_right h,relabel] using a
  | trans _ _ a b => exact a.trans b
  | mono _ le a => exact a.mono le

theorem Runs.back (a : Runs D r m z s xs n) (P : Rule I Γ Q) (done : Q) (start : R) :
    Runs (chain P done D start) (.inr r) m (.inr z) s xs n := by
  induction a with
  | refl => exact .refl _ _
  | single b eq =>
    exact .single b (congrArg (fun x : R × Store I Γ × List Bool => (Sum.inr (α:=Q) x.1,x.2)) eq)
  | trans _ _ a b => exact a.trans b
  | mono _ le a => exact a.mono le

theorem Runs.follow (a : Runs P q m done s xs n) (hp : Stopped P done)
    (b : Runs D start s z v ys k) :
    Runs (chain P done D start) (.inl q) m (.inr z) v (xs++ys) (n+1+k) := by
  have sw : Runs (chain P done D start) (.inl done) s (.inr start) s [] 1 :=
    .single false (by simp only [step,chain,ite_true]; rfl)
  have h := (a.front hp D start).trans sw
  rw [List.append_nil] at h
  exact h.trans (b.back P done start)

end BitTape.Draw
#print axioms BitTape.Draw.Runs.follow
