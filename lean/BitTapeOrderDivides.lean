module

public import BitTapeOrderMap

@[expose] public section

/-! Short-circuit divisibility, saving and restoring only the visited
prefix. The untested suffix remains in place at the first failure. -/
namespace BitTape.Order.Lift
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Add (term Port bank)
open BitTape.Order.Stream (L record word)


namespace All
open BitTape.Order.Stream (Stack st Tail)
open BitTape.Order.Stream.Shift (action)

def keep (b : Bool) (a : L) := if b && a.head?.isSome then [Cell.mark] else []
def tag (b : Bool) : L := if b then [] else [.bit false]

inductive PC where
  | start | check | emit | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.start,.check,.emit,.done},by intro i; cases i <;> simp⟩

def bumps (z g : Cmd Cell) : Stack → Cmd Cell
  | .z => z
  | .go => g
  | _ => .stay

def rule : Rule Stack Cell PC
  | .start,v => (.done,bumps .stay (if (v .b).isSome then .push .mark else .stay))
  | .check,v => match v .z with
    | some (.bit true) => (.done,bumps .pop (if (v .b).isSome then .stay else .pop))
    | _ => (.done,bumps .stay .pop)
  | .emit,v => (.done,bumps (if (v .z).isSome then .stay else .push (.bit true)) .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stop : Stopped rule .done := fun _ => rfl

def act (p : PC) := (Sweep.identity Stack).call rule p .done stop

theorem act_run {pc : PC} {m s : Store Stack Cell} (h : Runs rule pc m .done s 1) :
    (act pc).Exec m s 1 := (Sweep.identity Stack).invoke stop h
      (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)

def state (q : ℤ) (a s : L) (b : Bool) := st [] a (term q) [] (tag b) s [] (keep b a)

def body (P : Block Port) :=
  (((Stream.second.subcall (action (.read true))).seq (Stream.coeff.subcall (reverse P))).seq
    (Block.clear .y)).seq (act .check)

def final := (Stream.restore.subcall (action (.turn false))).seq (act .emit)

theorem final_run (q : ℤ) (a s : L) (b : Bool) (h : keep b a=[]) :
    final.Exec (state q a s b) (st [] (s.reverse++a) (term q) [] [.bit b] [] [] []) (s.length+3) := by
  let t := st [] (s.reverse++a) (term q) [] (tag b) [] [] []
  have emit : (act .emit).Exec t (st [] (s.reverse++a) (term q) [] [.bit b] [] [] []) 1 := by
    apply act_run
    cases b <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  have restore := Stream.restore.subrun (m:=st [] a (term q) [] (tag b) s [] []) (s:=t)
    (Stream.Shift.turn_exec s a [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  unfold state; rw [h]
  exact restore.seq emit

theorem check (q : ℤ) (a s : L) (b : Bool) :
    (act .check).Exec (st [] a (term q) [] [.bit b] s [] [.mark]) (state q a s b) 1 := by
  apply act_run
  cases a <;> cases b <;> exact Runs.one rfl (fun i => by cases i <;> rfl)

theorem body_run {P : Block Port} {C : ℕ} (H : Divides P C) (A : ℕ) (q : ℤ)
    (pos : 0<q) (x : ℤ) (a s : L) :
    (body P).Exec (state q (record x++a) s true)
      (state q a ((record x).reverse++s) (decide (q ∣ x))) (C*divideTicks A x q+3*width x+8) := by
  let r := (record x).reverse++s
  let v := decide (q ∣ x)
  let t := st [] a (term q) (term x) [] r [] [.mark]
  let u := st [] a (term q) (term x) [.bit v] r [] [.mark]
  let w := st [] a (term q) [] [.bit v] r [] [.mark]
  have load := Stream.second.subrun (m:=state q (record x++a) s true) (s:=t)
    (Stream.Shift.read_exec true x a s)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have cmp := Stream.coeff.subrun (m:=t) (s:=u) (reversed (H A q x pos))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have blank := Block.clear_exec (m:=u) (s:=w) .y (a:=term x) rfl rfl
    (by intro i e; cases i <;> first | rfl | contradiction)
  have size : (term x).length = width x := Add.term_length _
  exact (((load.seq cmp).seq blank).seq (check q a r v)).mono (by omega)

theorem loop_run {P : Block Port} {C : ℕ} (H : Divides P C) (A : ℕ) (q : ℤ) (pos : 0<q)
    (p : Word) (s : L) :
    Tail (body P) final .go (state q (word p) s true)
      (st [] (s.reverse++word p) (term q) [] [.bit (dividesRun A q p).1] [] [] [])
      ((C+1)*(dividesRun A q p).2+s.length+5) := by
  induction p generalizing s with
  | nil =>
    have h := final_run q [] s true rfl
    exact Tail.exit rfl h (by omega)
  | cons x p ih =>
    have d := divide_le A x q
    have row := body_run H A q pos x (word p) s
    have test : state q (record x++word p) s true .go ≠ [] := by intro e; cases e
    rw [dividesRun]
    split
    case isTrue h =>
      rw [decide_eq_true h] at row
      have follow := ih ((record x).reverse++s)
      simp only [List.reverse_append,List.reverse_reverse,List.append_assoc] at follow
      simp only [Stream.word_cons]
      apply Tail.iter test row follow
      simp only [List.length_append,List.length_reverse,Stream.record_length]
      have e (t r : ℕ) : (C+1)*(t+r) = C*t+t+(C+1)*r := by ring
      rw [e]
      omega
    case isFalse h =>
      rw [decide_eq_false h] at row
      have endstep := final_run q (word p) ((record x).reverse++s) false rfl
      simp only [List.reverse_append,List.reverse_reverse,List.append_assoc] at endstep
      simp only [Stream.word_cons]
      refine Tail.iter test row (Tail.exit rfl endstep (le_refl _)) ?_
      simp only [List.length_append,List.length_reverse,Stream.record_length,add_mul,one_mul]
      omega

def binding : Link Stack Port where
  toSlot
    | .a => none
    | .b => some .y
    | .x => some .x
    | .y => none
    | .z => some .out
    | .s => none
    | .u => none
    | .go => none
  fromSlot
    | .y => some .b
    | .x => some .x
    | .out => some .z
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def block (P : Block Port) := binding.subcall ((act .start).seq (((body P).loop .go).seq final))

theorem exec {P : Block Port} {C : ℕ} (H : Divides P C) (A : ℕ) (q : ℤ) (pos : 0<q)
    (p : Word) : (block P).Exec (bank (term q) (word p) [])
      (bank (term q) (word p) [.bit (dividesRun A q p).1]) ((C+1)*(dividesRun A q p).2+7) := by
  have start : (act .start).Exec (st [] (word p) (term q) [] [] [] [] []) (state q (word p) [] true) 1 := by
    apply act_run
    generalize word p = a
    cases a <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  have h := start.seq (loop_run H A q pos p []).exec
  apply Block.Exec.mono (binding.subrun h (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e))
  simp only [List.length_nil]
  omega

end All
end BitTape.Order.Lift
#print axioms BitTape.Order.Lift.All.exec
