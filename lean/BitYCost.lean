module

public import BitXHeapEval
public import BitXCodeNat

@[expose] public section

/-! Compositional upper bounds on visits of the actual tree interpreter.
A call charges the callee body, while the application node charges both
operand evaluations and the call instruction. -/
namespace BitYCost
open BitXCode BitXHeap.Tree

def Within (p ρ y : T) (n : ℕ) : Prop := ∃ i ≤ n, Counted p ρ y i

def Call (f x y : T) (n : ℕ) : Prop :=
  ∃ body capture, f = .pair body capture ∧ Within body (.pair x f) y n

variable {a b c d e f g p q x y z ρ : T} {i j k n : ℕ}

theorem exact_cost (h : Counted p ρ y n) : Within p ρ y n := ⟨n,le_rfl,h⟩

namespace Within

theorem value (h : Within p ρ y n) : Eval p ρ y := by
  obtain ⟨_,_,r⟩ := h
  exact r.value

theorem mono (h : Within p ρ y i) (le : i ≤ j) : Within p ρ y j := by
  obtain ⟨n,hn,r⟩ := h
  exact ⟨n,hn.trans le,r⟩

theorem literal : Within (.literal y) ρ y 1 := exact_cost .literal
theorem env : Within .env ρ ρ 1 := exact_cost .env
theorem lam : Within (.lam p) ρ (.pair p ρ) 1 := exact_cost .lam

theorem fst (h : Within p ρ x i) : Within (.fst p) ρ x.left (i+1) := by
  obtain ⟨_,l,r⟩ := h
  exact ⟨_,Nat.succ_le_succ l,.fst r⟩

theorem snd (h : Within p ρ x i) : Within (.snd p) ρ x.right (i+1) := by
  obtain ⟨_,l,r⟩ := h
  exact ⟨_,Nat.succ_le_succ l,.snd r⟩

theorem left (h : Within p ρ (.pair x y) i) : Within (.fst p) ρ x (i+1) := h.fst
theorem right (h : Within p ρ (.pair x y) i) : Within (.snd p) ρ y (i+1) := h.snd

theorem arg : Within .arg (.pair x f) x 2 := env.left
theorem self : Within .self (.pair x f) f 2 := env.right
theorem outer : Within .outer (.pair x (.pair f ρ)) ρ 3 := self.right

theorem mk (h : Within p ρ x i) (u : Within q ρ y j) :
    Within (.mk p q) ρ (.pair x y) (i+j+1) := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,s,t⟩ := u
  exact ⟨_,Nat.succ_le_succ (Nat.add_le_add l s),.mk r t⟩

theorem app (h : Within p ρ (.pair b c) i) (u : Within q ρ x j)
    (v : Within b (.pair x (.pair b c)) y k) : Within (.app p q) ρ y (i+j+k+1) := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,s,t⟩ := u
  obtain ⟨_,e,w⟩ := v
  exact ⟨_,Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add l s) e),.app r t w⟩

theorem no (h : Within p ρ .nil i) (u : Within a ρ y j) :
    Within (.branch p a b) ρ y (i+j+1) := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,s,t⟩ := u
  exact ⟨_,Nat.succ_le_succ (Nat.add_le_add l s),.no r t⟩

theorem yes (h : Within p ρ (.pair c d) i) (u : Within b ρ y j) :
    Within (.branch p a b) ρ y (i+j+1) := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,s,t⟩ := u
  exact ⟨_,Nat.succ_le_succ (Nat.add_le_add l s),.yes r t⟩

theorem positive (h : Within p ρ (num n) i) (pos : 0 < n) (u : Within b ρ y j) :
    Within (.branch p a b) ρ y (i+j+1) := by
  rw [num_pos pos] at h
  exact h.yes u

end Within

theorem Call.run (v : Call f x y k) (h : Within p ρ f i) (u : Within q ρ x j) :
    Within (.app p q) ρ y (i+j+k+1) := by
  obtain ⟨_,_,rfl,v⟩ := v
  exact .app h u v

theorem Call.value (v : Call f x y k) : Apply f x y := by
  obtain ⟨b,c,e,v⟩ := v
  exact ⟨b,c,e,v.value⟩

theorem Call.mono (v : Call f x y i) (le : i ≤ j) : Call f x y j := by
  obtain ⟨b,c,e,v⟩ := v
  exact ⟨b,c,e,v.mono le⟩

theorem Call.body (v : Within b (.pair x (.pair b c)) y k) : Call (.pair b c) x y k :=
  ⟨b,c,rfl,v⟩

end BitYCost

#print axioms BitYCost.Call.run
