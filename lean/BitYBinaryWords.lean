module

public import BitYBinaryDegree

@[expose] public section

/-! Generate the exact candidate order by appending the two high bits.
The size parameter of this proof can include the number of candidates. -/
namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSeed SparseBitSeed
open SparseBitPolynomial (Word)
set_option maxHeartbeats 2900000

variable {S α : Type} {e : S → T} {w n : S → ℕ} {a b : S → List α} {pack : α → T}

theorem append (h : Small w (fun s => (a s).length))
    (x : Fast e w (fun s => tree pack (a s))) (y : Fast e w (fun s => tree pack (b s))) :
    Fast e w (fun s => tree pack (a s++b s)) := by
  have eq (l t : List α) : l.foldr List.cons t = l++t := by
    induction l <;> simp_all only [List.foldr_cons,List.foldr_nil,List.nil_append,List.cons_append]
  apply equal (x:=fun s => tree pack ((a s).foldr List.cons (b s))) _
    (fun s => congrArg (tree pack) (eq _ _))
  apply fold (val:=fun _ => tree pack) (step:=fun _ => List.cons) (start:=b) h x y
  exact front.pair previous

theorem extend {p : S → List Word} (x : Fast e w (fun s => tree enc (p s)))
    (size : Small w (fun s => (p s).length))
    (length : Small w (fun u : S => (p u).foldr (fun a v => max a.length v) 0))
    (z : ZMod 2) : Fast e w (fun s => tree enc ((p s).map (fun t => t++[z]))) := by
  let push := fun t : Word => t++[z]
  let step := fun t ts => push t :: ts
  have eq (l : List Word) : l.foldr step [] = l.map push := by
    induction l with
    | nil => rfl
    | cons t ts ih => simp [step] at *

  apply equal (x:=fun s => tree enc ((p s).foldr step [])) _
    (fun s => congrArg (tree enc) (eq _))
  apply fold (val:=fun _ => tree enc) (step:=fun _ => step) (start:=fun _ => [])
    size x (Fast.const _)
  have m (a : Word) (l : List Word) (ha : a ∈ l) :
      a.length ≤ l.foldr (fun a v => max a.length v) 0 := by
    induction l with
    | nil => simp at ha
    | cons t ts ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl|h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  have len : Small (fun u : Node p => w u.s) (fun u => u.x.length) :=
    (length.pull (fun u : Node p => u.s)).mono (fun u => m _ _ (u.mem.mem List.mem_cons_self))
  exact (append (pack:=residue 2) (b:=fun _ => [z]) len front (Fast.const _)).pair previous

theorem longest (j : ℕ) (l : List Word) (m : ∀ x ∈ l, x.length ≤ j) :
    l.foldr (fun a v => max a.length v) 0 ≤ j := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact max_le (m x List.mem_cons_self) (ih fun y hy => m y (List.mem_cons_of_mem _ hy))

theorem low (h : Bounded e w n) (large : Small w (fun s => 2^n s)) :
    Fast e w (fun s => tree enc (lowWords (n s))) := by
  let v := fun (_ : S) i => tree enc (lowWords i)
  apply Fast.iterate (x:=v) h.num h.small (Fast.const _)
  let p := fun t : Index n => lowWords t.2.val
  let r := fun t : Index n => t.1
  have prev : Fast (inputs e n v) (w ∘ r) (fun t => tree enc (p t)) := state _ _ _ _
  have len : Small (w ∘ r) (fun t => (p t).length) :=
    (large.pull r).mono (fun t => by
      unfold p
      rw [lowWords_length]
      exact Nat.pow_le_pow_right (by decide) t.2.isLt.le)
  have wid : Small (w ∘ r) (fun t => (p t).foldr (fun a v => max a.length v) 0) := by
    apply (h.small.pull r).mono
    intro t
    exact longest _ _ (fun x hx => (lowWords_width hx).le.trans t.2.isLt.le)
  have first := extend prev len wid 0
  have second := extend prev len wid 1
  exact append (len.mono fun _ => by simp [p]) first second

theorem monics (h : Bounded e w n) (large : Small w (fun s => 2^n s)) :
    Fast e w (fun s => tree enc (candidates (n s))) := by
  exact extend (low h large) (large.mono fun s => (lowWords_length _).le)
    (h.small.mono fun s => longest _ _ (fun _ m => (lowWords_width m).le)) 1

end BitYBinary
set_option linter.hashCommand false in
#print axioms BitYBinary.low
