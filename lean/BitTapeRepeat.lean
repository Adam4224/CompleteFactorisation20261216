module

public import BitTapeCompile

@[expose] public section

/-! Repeat a fixed deterministic block once for each occupied tally
cell. Each iteration clears one tally cell and returns to the test
state. The loop does not inspect a number stored in external control. -/
namespace BitTape.Repeat
set_option synthInstance.maxSize 1024
set_option maxRecDepth 16000
variable {I Γ Q : Type} [DecidableEq Q]

abbrev PC (Q : Type) := Option (Option Q)
def start : PC Q := none
def done : PC Q := some none
def active (q : Q) : PC Q := some (some q)
def pair {α : Type} (a : α) (m : I → α) : Option I → α
  | none => a
  | some i => m i

def rule (P : Rule I Γ Q) (q r : Q) : Rule (Option I) Γ (PC Q)
  | none,h =>
    match h none with
    | none => (done, fun _ => .stay)
    | some _ => (active q, pair .pop (fun _ => .stay))
  | some none,_ => (done,fun _ => .stay)
  | some (some t),h =>
    if t = r then (start,fun _ => .stay) else
    let z := P t (fun i => h (some i))
    (active z.1,pair .stay z.2)

variable {P : Rule I Γ Q} {q r : Q}
theorem stopped (P : Rule I Γ Q) (q r : Q) : Stopped (rule P q r) done :=
  fun _ => rfl

theorem lift {m s : Store I Γ} {a b : Q} {n : ℕ} (stop : Stopped P r)
    (h : Runs P a m b s n) (q : Q) (counter : List Γ) :
    Runs (rule P q r) (active a) (pair counter m) (active b) (pair counter s) n := by
  induction h with
  | refl => exact .refl _ _
  | @single a m b s eq =>
    by_cases e : a=r
    · subst a
      have t : step P r m = (r,m) := by rw [step,stop]; rfl
      rw [t] at eq
      cases eq
      exact (Runs.refl _ _).mono (Nat.zero_le _)
    apply Runs.one
    · simp only [active,rule,ite_eq_right e]; exact congrArg (fun z => active z.1) eq
    · rintro (_|i)
      · simp only [active,rule,ite_eq_right e]; rfl
      · simp only [active,rule,ite_eq_right e]; exact congrArg (fun z => z.2 i) eq
  | trans _ _ x y => exact x.trans y
  | mono _ le x => exact x.mono le

theorem enter_once (m : Store I Γ) (c : Γ) (cs : List Γ) :
    Runs (rule P q r) start (pair (c::cs) m) (active q) (pair cs m) 1 :=
  Runs.one rfl (by rintro (_|i) <;> rfl)

theorem return_once (m : Store I Γ) (cs : List Γ) :
    Runs (rule P q r) (active r) (pair cs m) start (pair cs m) 1 := by
  apply Runs.one
  · simp [active,rule]
  · rintro (_|i) <;> simp only [active,rule,ite_true] <;> rfl

theorem run {X : Type} (encode : X → Store I Γ) (f : X → X) {n : ℕ}
    (stop : Stopped P r) (step : ∀ x, Runs P q (encode x) r (encode (f x)) n)
    (cs : List Γ) (x : X) :
    Runs (rule P q r) start (pair cs (encode x)) done
      (pair [] (encode (f^[cs.length] x))) (cs.length*(n+2)+1) := by
  induction cs generalizing x with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add,Function.iterate_zero_apply]
    exact Runs.one rfl (by rintro (_|i) <;> rfl)
  | cons c cs ih =>
    have first := (enter_once (P:=P) (q:=q) (r:=r) (encode x) c cs).trans (lift stop (step x) q cs)
    have go := (first.trans (return_once _ _)).trans (ih (f x))
    rw [List.length_cons,Function.iterate_succ_apply,Nat.succ_mul]
    exact go.mono (by omega)

end BitTape.Repeat
#print axioms BitTape.Repeat.run
