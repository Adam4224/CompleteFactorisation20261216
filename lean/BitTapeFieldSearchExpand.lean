module

public import BitTapeFieldSearchCount

@[expose] public section

namespace BitTape.FieldSearch
open SparseBitPolynomial (Word)
open SparseBitSeed (lowWords lowWords_width lowWords_length candidates search check)
open SparseBitField (seedWord)
open SparseFieldSeedSearch (picked)
open BitTape.ScaleMath (bit)
open BitXHeap (encode value)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {d i n : ℕ}
open BitXCode (T num residue)
open BitYFeasible (Small Fast Num)
open BitYCost (Within Call)
open BitYBinary (Vec enc)
open BitYList (tree)

def pack (b : ZMod 2) := T.bit (bit b)

theorem pack_eq (x : Word) : tree pack x = T.bits (x.map bit) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [tree,ih]
    rfl

theorem scalar {S : Type} {e : S → T} {w : S → ℕ} {x : S → ZMod 2}
    (h : Fast e w (fun s => pack (x s))) : Fast e w (fun s => residue 2 (x s)) := by
  obtain ⟨p,k,hk,a⟩ := h
  refine ⟨.branch p (.literal (num 0)) (.literal (num 1)),_,hk.add (.const 2),?_⟩
  intro s c
  have v := a s c
  have eq (b : ZMod 2) : b=0 ∨ b=1 := by revert b;decide
  dsimp only at v ⊢
  rcases eq (x s) with b|b <;> rw [b] at v ⊢
  · exact Within.no v Within.literal
  · exact Within.yes v Within.literal

theorem expand {S : Type} {e : S → T} {w : S → ℕ} {x : S → Word}
    (h : Fast e w (fun s => tree pack (x s))) (l : Small w (fun s => (x s).length)) :
    Vec e w x := by
  refine ⟨l,?_⟩
  have eq (a : Word) : a.foldr List.cons [] = a := by induction a <;> simp [*]
  apply BitYList.equal (x:=fun s => enc ((x s).foldr List.cons [])) _ (fun s => by rw [eq])
  apply BitYList.fold (val:=fun _ => enc) (step:=fun _ => List.cons) (start:=fun _ => []) l h (.const _)
  let v := BitYList.ctx (f:=x) e pack (fun _ => enc) (fun _ => List.cons) (fun _ => [])
  let r := fun u : BitYList.Node x => w u.s
  have z : Fast v r (fun u => pack u.x) := BitYList.front (f:=x) (pack:=pack)
    (e:=e) (w:=w) (val:=fun _ => enc) (step:=fun _ => List.cons) (start:=fun _ => [])
  have t : Fast v r (fun u => enc (u.xs.foldr List.cons [])) := BitYList.previous (f:=x)
    (e:=e) (w:=w) (pack:=pack) (val:=fun _ => enc) (step:=fun _ => List.cons) (start:=fun _ => [])
  exact (scalar (x:=fun u : BitYList.Node x => u.x) z).pair t

end BitTape.FieldSearch
#print axioms BitTape.FieldSearch.expand
