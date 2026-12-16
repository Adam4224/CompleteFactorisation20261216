module

public import BitYList
public import BitYSparseReduce

@[expose] public section

/-! Lift the checked GF(2) word programs to uniform bounds. Retain
length bounds on the actual result, separately from traversal cost. -/
namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSparseCode
open SparseBitPolynomial (Word)
open BitSparseScalarSlotTrace
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000

def enc := tree (residue 2)

theorem repr (a : Word) : RW a (enc a) := by
  induction a with
  | nil => rfl
  | cons x xs ih => exact ⟨_,_,rfl,rfl,ih⟩

theorem canon {a : Word} {x : T} (h : RW a x) : x = enc a := by
  induction a generalizing x with
  | nil => exact h
  | cons z xs ih =>
    obtain ⟨_,_,rfl,rfl,b⟩ := h
    rw [ih b]
    rfl

theorem project {p ρ : T} {z : Run Word} {m : ℕ} (h : Priced RW p ρ z m) :
    Within (.fst p) ρ (enc z.1) (m+1) := by
  obtain ⟨t,v,r⟩ := h
  rw [← canon r]
  exact v.left

variable {S : Type} {e : S → T} {w k n B : S → ℕ} {a b : S → Word}

structure Vec (e : S → T) (w : S → ℕ) (a : S → Word) : Prop where
  len : Small w (fun s => (a s).length)
  fast : Fast e w (fun s => enc (a s))

theorem Vec.const (z : Word) : Vec e w (fun _ => z) := ⟨.const _,.const _⟩

theorem Vec.bind {U : Type} {o : U → T} (x : Vec e w a) (r : U → S)
    (h : Fast o (fun u => w (r u)) (fun u => e (r u))) :
    Vec o (fun u => w (r u)) (fun u => a (r u)) :=
  ⟨x.len.pull r,Fast.bind r h x.fast⟩

theorem ticks (h : Small w B) : Small w (fun s => tick (B s)) :=
  (Small.const 256).mul (h.bits.add (.const 1))

theorem Vec.add (x : Vec e w a) (y : Vec e w b) :
    Vec e w (fun s => SparseBitPolynomial.add (a s) (b s)) := by
  refine ⟨(x.len.max y.len).mono (fun s => (SparseBitPolynomial.length_add _ _).le),?_⟩
  obtain ⟨p,_,hp,f⟩ := x.fast
  obtain ⟨q,_,hq,g⟩ := y.fast
  have h : Small w (fun s => (addRun (a s) (b s)).2) :=
    x.len.mono fun s => by rw [add_run]; exact min_le_left _ _
  have fee := (h.add (.const 1)).mul ((Small.const 3).mul (ticks h))
  refine ⟨.fst (walk BitYSparseCode.addBody p q),_,(((hp.add hq).add fee).add (.const 3)).add (.const 1),?_⟩
  intro s c
  have u := project (add_word (repr _) (repr _) le_rfl (f s c) (g s c))
  simp only [add_run] at u ⊢
  exact u

theorem Vec.mul (x : Vec e w a) (y : Vec e w b) :
    Vec e w (fun s => SparseBitPolynomial.mul (a s) (b s)) := by
  refine ⟨(x.len.add y.len).mono (fun s => SparseBitPolynomial.length_mul _ _),?_⟩
  obtain ⟨p,_,hp,f⟩ := x.fast
  obtain ⟨q,_,hq,g⟩ := y.fast
  have h : Small w (fun s => (mulRun (b s) (a s)).2) :=
    ((Small.const 1).add (x.len.mul ((x.len.add ((Small.const 3).mul y.len)).add (.const 2)))).mono
      fun s => (mul_slots _ _).trans (SparseBitCharges.mul_slots _ _)
  have fee := (h.add (.const 1)).mul ((Small.const 16).mul (ticks h))
  refine ⟨.fst (walk BitYSparseCode.mulBody p q),_,(((hp.add hq).add fee).add (.const 3)).add (.const 1),?_⟩
  intro s c
  have u := project (mul_word (repr _) (repr _) le_rfl (f s c) (g s c))
  rw [mul_value] at u
  exact u

theorem Vec.take (x : Vec e w a) (z : BitYSeed.Bounded e w k) :
    Vec e w (fun s => (a s).take (k s)) := by
  refine ⟨z.small.mono (fun s => by simp),?_⟩
  obtain ⟨p,_,hp,f⟩ := z.num.fast
  obtain ⟨q,_,hq,g⟩ := x.fast
  have h : Small w (fun s => (takeRun (k s) (a s)).2) :=
    z.small.mono fun s => by rw [take_run]; exact min_le_left _ _
  have fee := (h.add (.const 1)).mul ((Small.const 3).mul (ticks z.small))
  refine ⟨.fst (walk takeBody p q),_,(((hp.add hq).add fee).add (.const 3)).add (.const 1),?_⟩
  intro s c
  have b : (takeRun (k s) (a s)).2 ≤ k s := by rw [take_run]; exact min_le_left _ _
  have u := project (take_word (repr _) le_rfl b (f s c) (g s c))
  simp only [take_run] at u ⊢
  exact u

end BitYBinary
set_option linter.hashCommand false in
#print axioms BitYBinary.Vec.mul
