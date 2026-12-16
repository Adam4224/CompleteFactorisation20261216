module

public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. A bounded fair-bit reader returns a value and leaves its
unused suffix in place. The next reader can depend on the entire
returned transcript, including how many bits it used. -/
namespace FairStoppedSuffix

inductive Reader (α : Type*) where
  | done (result : α)
  | draw (zero one : Reader α)

namespace Reader
variable {α β : Type*}

def depth : Reader α → ℕ
  | .done _ => 0
  | .draw l r => max l.depth r.depth + 1

def read : Reader α → List Bool → Option (α × List Bool)
  | .done a, xs => some (a,xs)
  | .draw _ _, [] => none
  | .draw l _, false::xs => l.read xs
  | .draw _ r, true::xs => r.read xs

def bind : Reader α → (α → Reader β) → Reader β
  | .done a, k => k a
  | .draw l r, k => .draw (l.bind k) (r.bind k)

noncomputable def mean : Reader α → (α→ℝ) → ℝ
  | .done a, pay => pay a
  | .draw l r, pay => (l.mean pay+r.mean pay)/2

theorem execute_bind (t : Reader α) (k : α→Reader β) (xs : List Bool) :
    (t.bind k).read xs = match t.read xs with
      | none => none
      | some (a,rest) => (k a).read rest := by
  induction t generalizing xs with
  | done a => rfl
  | draw l r hl hr =>
    cases xs with
    | nil => rfl
    | cons b xs => cases b <;> simp [bind,read,hl,hr]

theorem mean_bind (t : Reader α) (k : α→Reader β) (pay : β→ℝ) :
    (t.bind k).mean pay = t.mean (fun a=>(k a).mean pay) := by
  induction t with
  | done => rfl
  | draw _ _ hl hr => simp [bind,mean,hl,hr]

theorem mean_const (t : Reader α) (c : ℝ) : t.mean (fun _=>c)=c := by
  induction t with
  | done => rfl
  | draw _ _ l r => simp [mean,l,r]

theorem mean_add (t : Reader α) (f g : α→ℝ) :
    t.mean (fun a=>f a+g a)=t.mean f+t.mean g := by
  induction t with
  | done => rfl
  | draw _ _ l r => simp [mean,l,r];ring

theorem mean_mul (t : Reader α) (f : α→ℝ) (c : ℝ) :
    t.mean (fun a=>f a*c)=t.mean f*c := by
  induction t with
  | done => rfl
  | draw _ _ l r => simp [mean,l,r];ring

/-- Uniform expectation over the literal bit lists of length n. -/
noncomputable def uniform : ℕ→(List Bool→ℝ)→ℝ
  | 0,f => f []
  | n+1,f => (uniform n (fun xs=>f (false::xs))+uniform n (fun xs=>f (true::xs)))/2

theorem uniform_const (n : ℕ) (c : ℝ) : uniform n (fun _=>c)=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [uniform,ih]

theorem uniform_take (n extra : ℕ) (f : List Bool→ℝ) :
    uniform (extra+n) (fun xs=>f (xs.take n))=uniform n f := by
  induction n generalizing f with
  | zero => simp [uniform,uniform_const]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [uniform,List.take]
    rw [ih (fun s=>f (false::s)), ih (fun s=>f (true::s))]

theorem uniform_suffix (t : Reader α) (b n : ℕ) (enough : t.depth≤b)
    (pay : α→List Bool→ℝ) :
    uniform (b+n) (fun xs=>match t.read xs with
      | none => 0 | some (a,rest) => pay a (rest.take n)) =
      t.mean (fun a=>uniform n (pay a)) := by
  induction t generalizing b with
  | done a => exact uniform_take n b (pay a)
  | draw l r hl hr =>
    cases b with
    | zero => simp [depth] at enough
    | succ b =>
      have le : l.depth≤b ∧ r.depth≤b := by simpa [depth] using enough
      rw [Nat.succ_add]
      simp only [uniform,read,mean]
      rw [hl b le.1,hr b le.2]

/-- Each coin request costs one random head advance. A pure transition
can spend a unit of the step allowance without moving that head. -/
inductive Instruction (σ α : Type*) where
  | returnValue (a : α)
  | advance (s : σ)
  | toss (left right : σ)

def bounded {σ : Type*} (step : σ→Instruction σ α) : ℕ→σ→Reader (Option α)
  | 0,s => match step s with
    | .returnValue a => .done (some a)
    | _ => .done none
  | t+1,s => match step s with
    | .returnValue a => .done (some a)
    | .advance x => bounded step t x
    | .toss l r => .draw (bounded step t l) (bounded step t r)

theorem bounded_depth {σ : Type*} (step : σ→Instruction σ α) (t : ℕ) (s : σ) :
    (bounded step t s).depth≤t := by
  induction t generalizing s with
  | zero => cases h : step s <;> simp [bounded,h,depth]
  | succ n ih =>
    cases h : step s with
    | returnValue a => simp [bounded,h,depth]
    | advance x => simpa [bounded,h] using (ih x).trans (Nat.le_succ n)
    | toss l r => simpa [bounded,h,depth] using And.intro (ih l) (ih r)

end Reader
end FairStoppedSuffix
