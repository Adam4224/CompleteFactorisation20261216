module

public import BitYLinear
public import BitYBinaryWords

@[expose] public section

/-! Materialize the ordered candidate list within one linear budget. -/
namespace BitYSparseSeed
open BitXCode BitYFeasible BitYCost BitYList BitYSeed SparseBitSeed BitYBinary
open SparseBitPolynomial (Word)
set_option maxHeartbeats 2900000

theorem Linear.equal {S : Type} {e x y : S → T} {w : S → ℕ}
    (a : Linear e w x) (eq : ∀ s, x s = y s) : Linear e w y := funext eq ▸ a

variable {S α : Type} {e : S → T} {w n : S → ℕ} {a b : S → List α} {pack : α → T}

theorem append (h : ∀ s, (a s).length ≤ 2^w s)
    (x : Linear e w (fun s => tree pack (a s))) (y : Linear e w (fun s => tree pack (b s))) :
    Linear e w (fun s => tree pack (a s++b s)) := by
  have eq (l t : List α) : l.foldr List.cons t = l++t := by
    induction l <;> simp_all only [List.foldr_cons,List.foldr_nil,List.nil_append,List.cons_append]
  apply Linear.equal (x:=fun s => tree pack ((a s).foldr List.cons (b s))) _
    (fun s => congrArg (tree pack) (eq _ _))
  apply Linear.fold (val:=fun _ => tree pack) (step:=fun _ => List.cons) (start:=b) h x y
  exact front.pair previous

theorem extend {p : S → List Word} (x : Linear e w (fun s => tree enc (p s)))
    (size : ∀ s, (p s).length ≤ 2^w s)
    (length : Small w (fun u : S => (p u).foldr (fun a v => max a.length v) 0))
    (z : ZMod 2) : Linear e w (fun s => tree enc ((p s).map (fun t => t++[z]))) := by
  let push := fun t : Word => t++[z]
  let step := fun t ts => push t :: ts
  have eq (l : List Word) : l.foldr step [] = l.map push := by
    induction l with
    | nil => rfl
    | cons t ts ih => simp [step] at *

  apply Linear.equal (x:=fun s => tree enc ((p s).foldr step [])) _
    (fun s => congrArg (tree enc) (eq _))
  apply Linear.fold (val:=fun _ => tree enc) (step:=fun _ => step) (start:=fun _ => [])
    size x (lift (Fast.const _))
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
  exact (BitYBinary.append (pack:=residue 2) (b:=fun _ => [z]) len front (Fast.const _)).pair previous

theorem low : Linear num id (fun s => tree enc (lowWords s)) := by
  let v := fun (_ : ℕ) i => tree enc (lowWords i)
  have n : Num num id id := Num.of_small Small.scale Fast.input
  apply Linear.iterate (t:=v) n Small.scale (Fast.const _)
  let p := fun t : Index (@id ℕ) => lowWords t.2.val
  let r := fun t : Index (@id ℕ) => t.1
  have prev : Linear (inputs num id v) r (fun t => tree enc (p t)) := lift (state num id id v)
  have len (t : Index (@id ℕ)) : (p t).length ≤ 2^r t := by
    unfold p
    rw [lowWords_length]
    exact Nat.pow_le_pow_right (by decide) t.2.isLt.le
  have wid : Small r (fun t => (p t).foldr (fun a v => max a.length v) 0) :=
    Small.scale.mono (fun t => longest _ _ (fun x hx => (lowWords_width hx).le.trans t.2.isLt.le))
  have first := extend prev len wid 0
  have second := extend prev len wid 1
  exact append (fun t => by rw [List.length_map]; exact len t) first second

theorem monics : Linear num id (fun s => tree enc (candidates s)) := by
  exact extend low (fun s => (lowWords_length _).le)
    (Small.scale.mono fun s => longest _ _ (fun _ m => (lowWords_width m).le)) 1

end BitYSparseSeed
set_option linter.hashCommand false in
#print axioms BitYSparseSeed.monics
