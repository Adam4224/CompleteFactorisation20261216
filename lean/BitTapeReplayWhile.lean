module

public import BitTapeStack

@[expose] public section

/-! Repeat a block until its own input tape is empty. The loop
never pops a tally. Each successful test allows one invocation
whose proof accounts for consuming the next record. -/
namespace BitTape.Replay.While
set_option autoImplicit false
variable {I Γ Q : Type} [DecidableEq Q]

abbrev PC (Q : Type) := Option (Option Q)
def start : PC Q := none
def done : PC Q := some none
def active (q : Q) : PC Q := some (some q)

def rule (i : I) (P : Rule I Γ Q) (q r : Q) : Rule I Γ (PC Q)
  | none,h =>
    match h i with
    | none => (done,fun _=>.stay)
    | some _ => (active q,fun _=>.stay)
  | some none,_ => (done,fun _=>.stay)
  | some (some t),h =>
    if t=r then (start,fun _=>.stay) else
    let z := P t h
    (active z.1,z.2)

theorem stopped (i : I) (P : Rule I Γ Q) (q r : Q) : Stopped (rule i P q r) done :=
  fun _=>rfl

variable {P : Rule I Γ Q} {q r : Q} {i : I} {m s : Store I Γ}

theorem lift {a b : Q} {n : ℕ} (stop : Stopped P r)
    (h : Runs P a m b s n) (q : Q) (i : I) :
    Runs (rule i P q r) (active a) m (active b) s n := by
  induction h with
  | refl => exact .refl _ _
  | @single a m b s eq =>
    by_cases e : a=r
    · subst a
      have t : step P r m = (r,m) := by rw [step,stop]; rfl
      rw [t] at eq
      cases eq
      exact (Runs.refl _ _).mono (Nat.zero_le _)
    exact .single (by
      simpa only [step,active,rule,ite_eq_right e] using
        congrArg (fun z : Q × Store I Γ=>(active z.1,z.2)) eq)
  | trans _ _ x y => exact x.trans y
  | mono _ h x => exact x.mono h

theorem once {n : ℕ} (read : m i≠[]) (stop : Stopped P r) (run : Runs P q m r s n) :
    Runs (rule i P q r) start m start s (n+2) := by
  have a : Runs (rule i P q r) start m (active q) m 1 := by
    cases eq : m i with
    | nil => contradiction
    | cons a t =>
      apply Runs.single
      simp only [step,start,rule,peek,eq,List.head?_cons]
      rfl
  have b : Runs (rule i P q r) (active r) s start s 1 := by
    apply Runs.single
    simp only [step,active,rule,ite_true]
    rfl
  exact ((a.trans (lift stop run q i)).trans b).mono (by omega)

theorem exit (read : m i=[]) :
    Runs (rule i P q r) start m done m 1 := by
  apply Runs.single
  simp only [step,start,rule,peek,read,List.head?_nil]
  rfl

end BitTape.Replay.While
#print axioms BitTape.Replay.While.once
