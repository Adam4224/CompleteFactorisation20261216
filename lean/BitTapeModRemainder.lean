module

public import BitTapeVerifyStart
public import BitTapeVerifyRound
public import BitTapeLink

@[expose] public section

/-! A retained low-first remainder operation. The division transitions
are the same bounded subtract/restore rounds as exit verification. -/
namespace BitTape.Mod.Rem
open BitXHeap (encode reduce rem value)

inductive PC where
  | numerator
  | divisor
  | rewind
  | work (q : Verify.PC)
  deriving Fintype, DecidableEq

def store (x d a b r old diff : List Cell) : Store Verify.Stack Cell :=
  Verify.store x d a b r old diff []

def setup (x d r : List Cell) : Store Verify.Stack Cell := store x d [] [] r [] []

def done : PC := .work (.zeroRem false)

def prepX (c : Cell) : Verify.Stack → Cmd Cell
  | .x => .pop
  | .xBack => .push c
  | _ => .stay

def prepD (c : Cell) : Verify.Stack → Cmd Cell
  | .d => .pop
  | .dBack => .push c
  | .rem => .push (.bit false)
  | _ => .stay

def takeD (c : Cell) : Verify.Stack → Cmd Cell
  | .d => .push c
  | .dBack => .pop
  | _ => .stay

def rule : Rule Verify.Stack Cell PC
  | .numerator, v =>
    match v .x with
    | some c => (.numerator, prepX c)
    | none => (.divisor, fun _ => .stay)
  | .divisor, v =>
    match v .d with
    | some c => (.divisor, prepD c)
    | none => (.rewind, fun _ => .stay)
  | .rewind, v =>
    match v .dBack with
    | some c => (.rewind, takeD c)
    | none => (.work (.loop false), fun _ => .stay)
  | .work q, v =>
    if q = .zeroRem false then (done, fun _ => .stay)
    else (PC.work (Verify.rule q v).1,(Verify.rule q v).2)

theorem stopped : Stopped rule done := fun _ => rfl

private def terminal : Verify.PC → Prop
  | .done | .zeroRem _ => True
  | _ => False

private theorem terminal_step (q : Verify.PC) (v : View Verify.Stack Cell) (h : terminal q) :
    terminal (Verify.rule q v).1 := by
  cases q <;> try cases h
  case done => trivial
  case zeroRem b =>
    simp only [Verify.rule]
    split <;> trivial

private theorem terminal_runs {q r : Verify.PC} {s t : Store Verify.Stack Cell} {n : ℕ}
    (h : Runs Verify.rule q s r t n) : terminal q → terminal r := by
  induction h with
  | refl => exact id
  | @single q s r t eq =>
    intro term
    have pc : (Verify.rule q (peek s)).1 = r := congrArg Prod.fst eq
    rw [←pc]
    exact terminal_step q (peek s) term
  | trans _ _ a b => exact b ∘ a
  | mono _ _ ih => exact ih

private theorem lift_interior {q r : Verify.PC} {s t : Store Verify.Stack Cell} {n : ℕ}
    (h : Runs Verify.rule q s r t n) (interior : ¬ terminal r) :
    Runs rule (.work q) s (.work r) t n := by
  induction h with
  | refl => exact .refl _ _
  | @single q s r t eq =>
    have hq : q ≠ .zeroRem false := by
      intro e
      subst q
      exact interior (terminal_runs (.single eq) (by trivial))
    have lifted := congrArg (fun p : Verify.PC × Store Verify.Stack Cell => (PC.work p.1,p.2)) eq
    exact .single (by simpa only [step,rule,ite_eq_right hq] using lifted)
  | trans left right a b => exact (a (fun h => interior (terminal_runs right h))).trans (b interior)
  | mono _ le ih => exact (ih interior).mono le

private theorem seed_x (x d xb : List Cell) :
    Runs rule .numerator (store x d xb [] [] [] []) .divisor
      (store [] d (x.reverse ++ xb) [] [] [] []) (x.length+1) := by
  induction x generalizing xb with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c x ih =>
    have s : Runs rule .numerator (store (c :: x) d xb [] [] [] []) .numerator
        (store x d (c :: xb) [] [] [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using s.trans (ih (c :: xb))

private theorem seed_d (d xb db r : List Cell) :
    Runs rule .divisor (store [] d xb db r [] []) .rewind
      (store [] [] xb (d.reverse ++ db) (List.replicate d.length (.bit false) ++ r) [] []) (d.length+1) := by
  induction d generalizing db r with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c d ih =>
    have s : Runs rule .divisor (store [] (c :: d) xb db r [] []) .divisor
        (store [] d xb (c :: db) (.bit false :: r) [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1,List.replicate_succ'] using
      s.trans (ih (c :: db) (.bit false :: r))

private theorem rewind_d (xb db d r : List Cell) :
    Runs rule .rewind (store [] d xb db r [] []) (.work (.loop false))
      (store [] (db.reverse ++ d) xb [] r [] []) (db.length+1) := by
  induction db generalizing d with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c db ih =>
    have s : Runs rule .rewind (store [] d xb (c :: db) r [] []) .rewind
        (store [] (c :: d) xb db r [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using s.trans (ih (c :: d))

private theorem rounds (d rev r : List Bool) (x : List Cell) (width : r.length = d.length) :
    Runs rule (.work (.loop false)) (store x (bits d) (bits rev) [] (bits r) [] []) done
      (setup ((bits rev).reverse ++ x) (bits d) (bits (rev.foldl (fun r b => reduce d b r) r)))
      (rev.length*(2*d.length+3)+1) := by
  induction rev generalizing r x with
  | nil =>
    simpa [bits,setup] using (show Runs rule (.work (.loop false)) (setup x (bits d) (bits r))
      done (setup x (bits d) (bits r)) 1 from Runs.one rfl (fun i => by cases i <;> rfl))
  | cons b rev ih =>
    have h := lift_interior (Verify.digit d r b false x (bits rev) width) (by simp [terminal])
    have next := ih (reduce d b r) (.bit b :: x) (Verify.reduce_width d b r width)
    simp only [List.foldl_cons,bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (h.trans next).mono (by rw [List.length_cons,Nat.add_mul,one_mul]; omega)

private theorem fold_high (d x : List Bool) :
    x.reverse.foldl (fun r b => reduce d b r) (encode d.length 0) = rem d x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [List.reverse_cons,List.foldl_append,rem,ih]

def price (a b : ℕ) : ℕ := a*(2*b+4)+2*b+4

theorem price_le (a b : ℕ) : price a b ≤ 4*(a+1)*(b+1) := by
  unfold price
  ring_nf
  omega

theorem runs (x d : List Bool) :
    Runs rule .numerator (setup (bits x) (bits d) []) done
      (setup (bits x) (bits d) (bits (rem d x))) (price x.length d.length) := by
  have a := seed_x (bits x) (bits d) []
  have b := seed_d (bits d) (bits x).reverse [] []
  have c := rewind_d (bits x).reverse (bits d).reverse [] (List.replicate d.length (.bit false))
  have e := rounds d x.reverse (encode d.length 0) [] (BitXHeap.encode_length _ _)
  have reverse_bits : bits x.reverse = (bits x).reverse := by simp [bits]
  have zero : bits (encode d.length 0) = List.replicate d.length (.bit false) := by
    rw [Verify.encode_zero]
    simp [bits,List.map_replicate]
  rw [reverse_bits,zero,fold_high] at e
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,Verify.bits_length] at a b c e
  exact (((a.trans b).trans c).trans e).mono (by unfold price; simp only [Nat.mul_add]; omega)

end BitTape.Mod.Rem
#print axioms BitTape.Mod.Rem.runs
