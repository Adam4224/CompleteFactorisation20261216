module

public import BitTapePackDecoder
public import BitTapeTreeCubic
public import BitTapeSubcall

@[expose] public section

/-! Invoke one bounded local machine per record, with a fresh temporary
heap. Its next state is the only tree carried from one call to the next.
A final sweep reverses the emitted stream into its required order. -/
namespace BitTape.Packing.Walk
open BitXCode (T num)
open BitTape.TreeIO (width tape)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 60000

open BitYCost (Call)
open BitYBackend (Rate Cost)
open TreeIO (cubic)

def evaluator : Link Pair.Port Port where
  toSlot
    | .x => some .ctx
    | .second => some .flag
    | _ => none
  fromSlot
    | .ctx => some .x
    | .flag => some .second
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro i j h;cases i <;> cases h <;> rfl

def flipRule : Rule Port Cell Bool
  | true,v =>
    match v .out with
    | some c => (true,bank (.push c) .stay .pop .stay .stay)
    | none => (false,fun _ => .stay)
  | false,_ => (false,fun _ => .stay)

def finish := (Sweep.identity Port).call flipRule true false (fun _ => rfl)

theorem flip (s : L) (x : T) (y : L) :
    Runs flipRule true (place s x y) false (place (y.reverse++s) x []) (y.length+1) := by
  induction y generalizing s with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons c y ih =>
    have h : Runs flipRule true (place s x (c::y)) true (place (c::s) x y) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (c::s))).mono (by omega)

theorem finish_run (y : L) (h : T) :
    finish.Exec (place [] h y.reverse) (place y h []) (y.length+1) := by
  have u := flip [] h y.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at u
  exact (Sweep.identity Port).invoke (fun _=>rfl) u
    (fun _ => rfl) (fun _ => rfl) (by intro i e;cases e)

noncomputable section
def once (p : T) := beginBlock.seq ((evaluator.subcall (TreeIO.body p)).seq emit)
def block (p : T) := ((once p).loop .src).seq finish

def Step (p : T) (M : ℕ) (x h : T) (ys : L) (h' : T) : Prop :=
  ∃ n, Call p (.pair x h) (.pair (.pair (cells ys) h') (.bit false)) n ∧
    n≤M ∧ width x≤M ∧ width h≤M ∧ width h'≤M ∧ ys.length≤M

def unit (p : T) (M : ℕ) := cubic p (600*(M+1))+12*M+6

theorem once_run {p x h h' : T} {ys : L} {M : ℕ} (ok : Step p M x h ys h') (s u : L) :
    (once p).Exec (place (segment x++s) h u) (place s h' (ys.reverse++u)) (unit p M) := by
  obtain ⟨n,c,cn,cx,ch,ct,cy⟩ := ok
  have proof := (TreeIO.one c).mono (TreeIO.cubic_bound _ _ _ _ _ (600*(M+1)) (by
    simp only [TreeIO.visits,TreeIO.pair_width]
    have a := cells_length ys
    omega))
  have eval : (evaluator.subcall (TreeIO.body p)).Exec
      (bank s (tape (.pair x h)) u [] [.bit true]) (place s (.pair (cells ys) h') u)
      (cubic p (600*(M+1))) := by
    apply evaluator.subrun proof
    · intro i;cases i <;> rfl
    · intro i;cases i <;> rfl
    · intro i e;cases i <;> first | rfl | cases e
  exact ((begin_run x h s u).seq (eval.seq (emit_exec ys s u h'))).mono (by unfold unit;omega)

variable {A : Type} {p : T} {M : ℕ}

/-- The inductive specification can use different short states for
different records. No uniform bound on the whole input is needed. -/
inductive Rounds (p : T) (M : ℕ) : L → T → L → T → ℕ → Prop
  | stop (h : T) : Rounds p M [] h [] h 0
  | step {x h h' z : T} {s y ys : L} {n : ℕ} (run : Step p M x h y h')
      (tail : Rounds p M s h' ys z n) : Rounds p M (segment x++s) h (y++ys) z (n+1)

variable {s y : L} {h z : T} {n : ℕ}
theorem Rounds.length (w : Rounds p M s h y z n) : y.length ≤ n*M := by
  induction w with
  | stop => exact Nat.zero_le _
  | step a _ ih =>
    obtain ⟨_,_,_,_,_,_,b⟩ := a
    rw [List.length_append,Nat.add_mul,one_mul]
    omega

theorem Rounds.loop (w : Rounds p M s h y z n) (u : L) :
    ((once p).loop .src).Exec (place s h u) (place [] z (y.reverse++u)) (n*(unit p M+2)+1) := by
  induction w generalizing u with
  | stop h => rw [zero_mul,zero_add];exact Block.exit (once p) (i:=.src) (m:=place [] h u) rfl
  | @step x h h' z s v vs n run _ ih =>
    have t : place (segment x++s) h u .src ≠ [] := by simp [place,bank,segment]
    rw [List.reverse_append,List.append_assoc]
    exact ((once_run run s u).iter t (ih (v.reverse++u))).mono
      (by rw [Nat.add_mul,one_mul];omega)

def price (p : T) (M n : ℕ) := n*(unit p M+2)+1+1+(n*M+1)

theorem Rounds.exec (w : Rounds p M s h y z n) :
    (block p).Exec (place s h []) (place y z []) (price p M n) := by
  have e := w.loop []
  rw [List.append_nil] at e
  exact (e.seq (finish_run y z)).mono (by have := w.length;unfold price;omega)

theorem all {f : A → T} {g : A → L} (xs : List A) (h : T)
    (each : ∀ x∈xs, Step p M (f x) h (g x) h) :
    Rounds p M (batch f xs) h (xs.flatMap g) h xs.length := by
  induction xs with
  | nil => exact .stop _
  | cons x xs ih =>
    exact .step (each x List.mem_cons_self) (ih (fun i e => each i (List.mem_cons_of_mem _ e)))

theorem price_rate {X : ℕ → Type} {a : ℝ} (p : T) {m n : Cost X} (mx : Rate 0 m) (nx : Rate a n) :
    Rate a (fun N x => price p (m N x) (n N x)) := by
  have c := Rate.c (X:=X)
  have t := TreeIO.cubic_rate p ((c 600).left (mx.add (c 1)))
  rw [zero_add,zero_add] at t
  have f := (t.add ((c 12).left mx)).add (c 6)
  have one := (c 1).widen nx.sign
  exact (((nx.right (f.add (c 2))).add one).add one).add ((nx.right mx).add one)

end
end BitTape.Packing.Walk
#print axioms BitTape.Packing.Walk.Rounds.exec
#print axioms BitTape.Packing.Walk.price_rate
