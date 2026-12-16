module

public import BitTapeWatchCore

@[expose] public section

/-! Each physical step consumes one budget mark and pushes a record.
The cleanup path either erases that record or applies its inverse. -/
namespace BitTape.Watch
variable {I Q : Type}

abbrev PC (I Q : Type) := (Q ⊕ Q × Moves I) ⊕ Q ⊕ Q ⊕ Q

def run (q : Q) : PC I Q := .inl (.inl q)
def save (q : Q) (d : Moves I) : PC I Q := .inl (.inr (q,d))
def clean (q : Q) : PC I Q := .inr (.inl q)
def erase (q : Q) : PC I Q := .inr (.inr (.inl q))
def done (q : Q) : PC I Q := .inr (.inr (.inr q))

def stay : Moves I := fun _ => .stay

def phase1 (d : Moves I) (c : Aux I → Cmd Cell) :=
  combine d (fun i => first (c i))

def phase2 (c : Aux I → Cmd Cell) : Moves (Stack I) :=
  combine stay (fun i => second (c i))

theorem paired (d : Moves I) (c : Aux I → Cmd Cell) (m : Surface I Cell) (b : Store (Aux I) Cell) :
    actions (phase2 c) (actions (phase1 d c) (combine m (mount b))) =
      combine (actions d m) (mount (update c b)) := by
  funext i
  cases i with
  | inl => rfl
  | inr i => exact local_step _ _

def budget (v : View (Stack I) Cell) := (v (.inr (.inl false))).isSome
def spent (v : View (Stack I) Cell) := (v (.inr (.inl true))).isSome

variable (M : Machine I Cell Q) (accept : Q → Bool)

def enabled (q : Q) (v : View (Stack I) Cell) : Bool := !M.stop q && budget v
def keep (q : Q) : Bool := M.stop q && accept q

def machine : Machine (Stack I) Cell (PC I Q) where
  stop
    | .inr (.inr (.inr _)) => true
    | _ => false
  ask
    | .inl (.inl q),v => enabled M q v && M.ask q (main v)
    | _,_ => false
  table
    | .inl (.inl q),v,b =>
      if enabled M q v then
        let z := M.table q (main v) b
        let d := inverse z.2 (main v)
        (save z.1 d,phase1 z.2 (grow d))
      else (clean q,stay)
    | .inl (.inr (q,d)),_,_ => (run q,phase2 (grow d))
    | .inr (.inl q),v,_ =>
      if spent v then
        (erase q,phase1 (if keep M accept q then stay else read v) shrink)
      else (done q,stay)
    | .inr (.inr (.inl q)),_,_ => (clean q,phase2 shrink)
    | .inr (.inr (.inr q)),_,_ => (done q,stay)

abbrev Outer (I Q : Type) := State (Stack I) Cell (PC I Q)
abbrev Inner (I Q : Type) := State I Cell Q

def active (x : Inner I Q) (n : ℕ) (l : Log I) : Outer I Q :=
  ⟨run x.control,surface x.tapes n l,x.cursor⟩
def clearing (x : Inner I Q) (n : ℕ) (l : Log I) : Outer I Q :=
  ⟨clean x.control,surface x.tapes n l,x.cursor⟩
def finish (x : Inner I Q) (n : ℕ) : Outer I Q :=
  ⟨done x.control,surface x.tapes n [],x.cursor⟩

theorem leave (w : Stream) (x : Inner I Q) (n : ℕ) (l : Log I)
    (h : M.stop x.control=true ∨ n=0) :
    (machine M accept).next w (active x n l) = clearing x n l := by
  have e : enabled M x.control (heads (surface x.tapes n l))=false := by
    rcases h with e|rfl
    · simp [enabled,e]
    · simp only [enabled,show budget (heads (surface x.tapes 0 l))=false from rfl,Bool.and_false]
  simp only [Machine.next,machine,active,run,Bool.false_eq_true,ite_false,e,
    Bool.false_and,Bool.toNat_false,Nat.add_zero]
  rfl

theorem finish_clean (w : Stream) (x : Inner I Q) (n : ℕ) :
    (machine M accept).next w (clearing x n []) = finish x n := rfl

theorem stopped (x : Inner I Q) (n : ℕ) : (machine M accept).stop (finish x n).control=true := rfl

omit M accept in
theorem finite [Fintype I] [Fintype Q] :
    Finite (Stack I) ∧ Finite (PC I Q) ∧ Finite (View (Stack I) Cell) := by
  classical
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape.Watch
#print axioms BitTape.Watch.leave
#print axioms BitTape.Watch.finite
