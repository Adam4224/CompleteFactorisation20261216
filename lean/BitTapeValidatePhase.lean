module

public import BitTapeStack

@[expose] public section

/-! Embed a proved local run in a controller that routes its stopped
states to the next phases. The switch itself changes no tape cells. -/
namespace BitTape.Validate
variable {I Γ Q S : Type}

def phase (loc : Rule I Γ Q) (tag : Q → S) (route : Q → Option S) (q : Q) (v : View I Γ) : S × (I → Cmd Γ) :=
  match route q with
  | some next => (next, fun _ => .stay)
  | none => (tag (loc q v).1, (loc q v).2)

theorem lift_run {loc : Rule I Γ Q} {whole : Rule I Γ S} {tag : Q → S} {route : Q → Option S}
    (ruleIs : ∀ q v, whole (tag q) v = phase loc tag route q v)
    (stops : ∀ q next, route q = some next → Stopped loc q)
    {q q' : Q} {m m' : Store I Γ} {n : ℕ} (h : Runs loc q m q' m' n) :
    Runs whole (tag q) m (tag q') m' n := by
  induction h with
  | refl => exact .refl _ _
  | @single q m q' m' hit =>
    cases e : route q with
    | none =>
      apply Runs.single
      have same := congrArg (fun p : Q × Store I Γ => (tag p.1,p.2)) hit
      simpa only [step,ruleIs,phase,e] using same
    | some next =>
      have halt := stops q next e (peek m)
      have eq : step loc q m = (q,m) := by rw [step,halt]; rfl
      rw [eq] at hit
      cases hit
      exact (Runs.refl _ _).mono (by decide)
  | trans _ _ a b => exact a.trans b
  | mono _ le a => exact a.mono le

theorem jump {loc : Rule I Γ Q} {whole : Rule I Γ S} {tag : Q → S} {route : Q → Option S}
    (ruleIs : ∀ q v, whole (tag q) v = phase loc tag route q v)
    {q : Q} {next : S} (go : route q = some next) (m : Store I Γ) : Runs whole (tag q) m next m 1 :=
  .single (by rw [step,ruleIs,phase,go]; rfl)

end BitTape.Validate
