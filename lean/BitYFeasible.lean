module

public import BitYCost
public import BitYArithmeticPrime

@[expose] public section

/-! Polynomial bounds uniform in the binary input length and the
dovetail index. Fast constructs one tree program shared by the entire
family. The caller's frame is arbitrary. -/
namespace BitYFeasible
open BitXCode BitXHeap.Tree BitYCost

variable {S : Type} {w f g : S → ℕ} {e : S → T} {x y : S → T}

def Small (w f : S → ℕ) : Prop :=
  ∃ m : ℕ, ∀ s, f s ≤ (w s + 2)^m

namespace Small

theorem mono (h : Small w f) (le : ∀ s, g s ≤ f s) : Small w g := by
  obtain ⟨m,b⟩ := h
  exact ⟨m,fun s => (le s).trans (b s)⟩

theorem const (n : ℕ) : Small w (fun _ => n) :=
  ⟨n,fun s => (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_left (by omega) n)⟩

theorem scale : Small w w := ⟨1,fun s => by simp⟩

theorem mul (a : Small w f) (b : Small w g) : Small w (fun s => f s * g s) := by
  obtain ⟨m,h⟩ := a
  obtain ⟨n,l⟩ := b
  exact ⟨m+n,fun s => by rw [pow_add]; exact Nat.mul_le_mul (h s) (l s)⟩

theorem add (a : Small w f) (b : Small w g) : Small w (fun s => f s + g s) := by
  obtain ⟨m,h⟩ := a
  obtain ⟨n,l⟩ := b
  refine ⟨m+n+1,fun s => ?_⟩
  have a := (h s).trans (Nat.pow_le_pow_right (by omega) (by omega : m ≤ m+n))
  have b := (l s).trans (Nat.pow_le_pow_right (by omega) (by omega : n ≤ m+n))
  rw [pow_succ]
  exact le_trans (by omega : f s + g s ≤ (w s+2)^(m+n) * 2)
    (Nat.mul_le_mul_left _ (by omega))

theorem pow (a : Small w f) (k : ℕ) : Small w (fun s => f s ^ k) := by
  obtain ⟨m,h⟩ := a
  exact ⟨m*k,fun s => by rw [pow_mul]; exact Nat.pow_le_pow_left (h s) k⟩

theorem bits (a : Small w f) : Small w (fun s => (f s).size) :=
  a.mono fun _ => Nat.size_le.mpr Nat.lt_two_pow_self

theorem pull {U : Type} (a : Small w f) (r : U → S) :
    Small (fun u => w (r u)) (fun u => f (r u)) := by
  obtain ⟨m,h⟩ := a
  exact ⟨m,fun u => h (r u)⟩

end Small

def Fast (e : S → T) (w : S → ℕ) (x : S → T) : Prop :=
  ∃ (p : T) (f : S → ℕ), Small w f ∧ ∀ s c, Within p (.pair (e s) c) (x s) (f s)

namespace Fast

theorem input : Fast e w e :=
  ⟨.arg,_,Small.const 2,fun _ _ => .arg⟩

theorem const (z : T) : Fast e w (fun _ => z) :=
  ⟨.literal z,_,Small.const 1,fun _ _ => .literal⟩

theorem pair (hx : Fast e w x) (hy : Fast e w y) : Fast e w (fun s => .pair (x s) (y s)) := by
  obtain ⟨p,_,hp,h⟩ := hx
  obtain ⟨q,_,hq,j⟩ := hy
  exact ⟨.mk p q,_,(hp.add hq).add (.const 1),fun s c => .mk (h s c) (j s c)⟩

theorem left (h : Fast e w (fun s => .pair (x s) (y s))) : Fast e w x := by
  obtain ⟨p,_,hp,h⟩ := h
  exact ⟨.fst p,_,hp.add (.const 1),fun s c => (h s c).left⟩

theorem right (h : Fast e w (fun s => .pair (x s) (y s))) : Fast e w y := by
  obtain ⟨p,_,hp,h⟩ := h
  exact ⟨.snd p,_,hp.add (.const 1),fun s c => (h s c).right⟩

theorem bind {U : Type} {e' : U → T} (r : U → S)
    (a : Fast e' (fun u => w (r u)) (fun u => e (r u))) (b : Fast e w x) :
    Fast e' (fun u => w (r u)) (fun u => x (r u)) := by
  obtain ⟨p,_,hp,h⟩ := a
  obtain ⟨q,_,hq,j⟩ := b
  exact ⟨.app (.lam q) p,_,(((Small.const 1).add hp).add (hq.pull r)).add (.const 1),
    fun u c => .app .lam (h u c) (j (r u) _)⟩

end Fast

structure Num (e : S → T) (w f : S → ℕ) : Prop where
  width : Small w (fun s => (f s).size)
  fast : Fast e w (fun s => num (f s))

namespace Num

theorem const (n : ℕ) : Num e w (fun _ => n) := ⟨(Small.const n).bits,.const _⟩

theorem of_small (a : Small w f) (b : Fast e w (fun s => num (f s))) : Num e w f :=
  ⟨a.bits,b⟩

theorem bind {U : Type} {e' : U → T} (b : Num e w f) (r : U → S)
    (a : Fast e' (fun u => w (r u)) (fun u => e (r u))) :
    Num e' (fun u => w (r u)) (fun u => f (r u)) :=
  ⟨b.width.pull r,Fast.bind r a b.fast⟩

theorem size (a : Num e w f) : Num e w (fun s => (f s).size) := by
  apply of_small a.width
  obtain ⟨p,_,hp,h⟩ := a.fast
  refine ⟨.app sizeCode p,_,(hp.add ((Small.const 38).mul a.width)).add (.const 6),?_⟩
  intro s c
  obtain ⟨i,hi,u⟩ := h s c
  exact Within.mono (BitYArithmetic.size_counted u) (by omega)

end Num
end BitYFeasible
#print axioms BitYFeasible.Num.size
