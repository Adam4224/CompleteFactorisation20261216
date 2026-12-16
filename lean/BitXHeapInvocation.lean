module

public import BitXHeapCost
public import BitXInterface

@[expose] public section

/-!
Binding the concrete physical account to X's factor-valued interface.
Only proofs are added to the instruction states and answers. The run and
path lemmas below erase these proofs, including on refusal and short input.
-/
namespace BitXHeap
open BitEpochCostCutoff BitXStop PrintedDovetailRound BitXInterface
set_option autoImplicit false

abbrev Checked (r l N : ℕ) := {s : State r l // Valid s N}

variable {r l N : ℕ}

def certify (N t : ℕ) (i : Instruction (State r l) ℕ)
    (h : match i with
      | .halt a => ∀ d, a = some d → Safe N d
      | .work _ u => Progress N t u
      | .fair _ u v => Progress N t u ∧ Progress N t v) :
    Instruction (Checked r l N) (Factor N) :=
  match i,h with
  | .halt none,_ => .halt none
  | .halt (some d),v => .halt (some ⟨d,v d rfl⟩)
  | .work e u,v => .work e ⟨u,v.1⟩
  | .fair e u v,k => .fair e ⟨u,k.1.1⟩ ⟨v,k.2.1⟩

def checkedStep (P : Program r l) (s : Checked r l N) :
    Instruction (Checked r l N) (Factor N) :=
  certify N s.val.top (step P s.val) (s.property.step P)

def erase : Instruction (Checked r l N) (Factor N) → Instruction (State r l) ℕ
  | .halt a => .halt (a.map Subtype.val)
  | .work e u => .work e u.val
  | .fair e u v => .fair e u.val v.val

theorem erase_step (P : Program r l) (s : Checked r l N) :
    erase (checkedStep P s) = step P s.val := by
  unfold checkedStep
  generalize_proofs h
  generalize step P s.val = a at h ⊢
  cases a with
  | halt a => cases a <;> rfl
  | work | fair => rfl

theorem checked_unit (P : Program r l) : UnitBody (checkedStep P (N := N)) := by
  intro s
  have h := step_unit P s.val
  rw [← erase_step] at h
  cases e : checkedStep P s <;> rw [e] at h <;> exact h

def eraseBill (b : Bill (Factor N)) : Bill ℕ :=
  ⟨b.paid,b.draws,b.result.map Subtype.val⟩

theorem erase_run (P : Program r l) (s : Checked r l N) (f : ℕ) (bits : Word) :
    eraseBill (bill (checkedStep P) s f bits) = bill (step P) s.val f bits := by
  unfold bill eraseBill
  induction f generalizing s bits with
  | zero =>
    rw [run,run,← erase_step]
    cases checkedStep P s <;> rfl
  | succ f ih =>
    have unit := checked_unit P s
    rw [run,run,← erase_step]
    cases e : checkedStep P s with
    | halt => rfl
    | work c t =>
      simp only [e] at unit
      simp only [erase, unit, Nat.zero_add,Nat.succ_le_succ_iff,Nat.zero_le,
        ite_true,Nat.succ_sub_one,← ih]
    | fair c t u =>
      simp only [e] at unit
      cases bits with
      | nil => simp [erase,unit]
      | cons b bs =>
        cases b <;> simp [erase,unit,← ih]

theorem liftPath (P : Program r l) {s : State r l} {tr : List (Option Bool)} {a : Option ℕ}
    (path : Path (step P) s tr a) (v : Valid s N) {d : Option (Factor N)}
    (answer : a = d.map Subtype.val) :
    Path (checkedStep P) (⟨s,v⟩ : Checked r l N) tr d := by
  induction path with
  | @halt s a eq =>
    apply Path.halt
    have e := erase_step P (⟨s,v⟩ : Checked r l N)
    rw [show (⟨s,v⟩ : Checked r l N).val = s from rfl,eq,answer] at e
    cases q : checkedStep P (⟨s,v⟩ : Checked r l N) with
    | halt y =>
      simp only [q,erase,Instruction.halt.injEq] at e
      have h : y = d := by
        cases y <;> cases d <;> simp_all [Subtype.ext_iff]
      rw [h]
    | _ => rw [q] at e; contradiction
  | @work s t tr a eq _ ih =>
    have e := erase_step P (⟨s,v⟩ : Checked r l N)
    rw [show (⟨s,v⟩ : Checked r l N).val = s from rfl,eq] at e
    cases q : checkedStep P (⟨s,v⟩ : Checked r l N) with
    | work c u =>
      rw [q] at e
      simp only [erase,Instruction.work.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact .work q (ih u.property answer)
    | _ => rw [q] at e; contradiction
  | @fair s t u tr a b eq _ ih =>
    have e := erase_step P (⟨s,v⟩ : Checked r l N)
    rw [show (⟨s,v⟩ : Checked r l N).val = s from rfl,eq] at e
    cases q : checkedStep P (⟨s,v⟩ : Checked r l N) with
    | fair c x y =>
      rw [q] at e
      simp only [erase,Instruction.fair.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      apply Path.fair b q
      cases b
      · exact ih x.property answer
      · exact ih y.property answer
    | _ => rw [q] at e; contradiction

def invocation (P : Program r l) (N k f : ℕ) : Invocation N where
  State := Checked r l N
  next := checkedStep P
  unit := checked_unit P
  entry := ⟨start P N k,(start_valid P N k).1⟩
  limit := f
  mount := Q r N.size k.size f.size
  extra := D r (N.size + k.size + f.size + 1) - 1

theorem completes (P : Program r l) (N k f : ℕ) {a : Option (Factor N)}
    {bits tail : Word} {tr : List (Option Bool)}
    (p : Path (step P) (start P N k) tr (a.map Subtype.val))
    (h : bits = coins tr ++ tail) : (invocation P N k f).Completes bits a tail tr :=
  ⟨liftPath P p (start_valid P N k).1 rfl,h⟩

theorem account_eq (P : Program r l) (N k f : ℕ) (bits : Word) (m : RAM) :
    eraseBill ((invocation P N k f).account bits) = (runRAM P N k f bits m).bill :=
  (erase_run P (⟨_,(start_valid P N k).1⟩ : Checked r l N) f bits).trans
    (sound P N k f bits m).same.symm

theorem invocation_charge (P : Program r l) (N k f : ℕ) (bits : Word) :
    let e := invocation P N k f
    cost P N k f bits ≤ e.mount + (e.extra+1)*((e.account bits).paid+1) ∧
    e.mount + (e.extra+1)*((e.account bits).paid+1) =
      Q r N.size k.size f.size + (1 + (run (step P) f f (start P N k) bits).paid) *
        D r (width N k f) := by
  have e : ((invocation P N k f).account bits).paid =
      (run (step P) f f (start P N k) bits).paid :=
    congrArg Bill.paid (erase_run P (⟨_,(start_valid P N k).1⟩ : Checked r l N) f bits)
  have d : (invocation P N k f).extra + 1 = D r (width N k f) :=
    Nat.sub_add_cancel (D_pos _ _)
  dsimp only
  rw [d,e,Nat.mul_comm,Nat.add_comm _ 1]
  exact ⟨cost_bound _ _ _ _ _,rfl⟩

end BitXHeap

set_option linter.hashCommand false in
#print axioms BitXHeap.completes
set_option linter.hashCommand false in
#print axioms BitXHeap.invocation_charge
