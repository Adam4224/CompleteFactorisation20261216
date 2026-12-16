module

public import BitXHeap
public import BitXCode

@[expose] public section

/-! Shared tree-heap interface. Null represents nil. Only the two links of
a non-null node are observed by the interpreter. All continuations are
immutable once installed and the stack is rooted at handle register 5. -/
namespace BitXHeap.Tree
open BitXCode
set_option autoImplicit false

variable {l : ℕ}

inductive Rep (m : Heap) (t : ℕ) : T → ℕ → Prop where
  | nil : Rep m t .nil 0
  | pair {x y : T} {i : ℕ} (pos : 0 < i) (le : i ≤ t)
      (left : Rep m t x ((m i).link false)) (right : Rep m t y ((m i).link true)) :
      Rep m t (.pair x y) i

structure Grows (s t : State 32 l) : Prop where
  le : s.top ≤ t.top
  mem : ∀ i ≤ s.top, t.mem i = s.mem i

inductive Segment (P : Program 32 l) : State 32 l → State 32 l → Prop where
  | refl (s) : Segment P s s
  | cons {s t u} (step : BitXHeap.step P s = .work 0 t) (tail : Segment P t u) : Segment P s u

variable {P : Program 32 l} {s t u : State 32 l}

theorem Grows.refl (s : State 32 l) : Grows s s := ⟨le_rfl,fun _ _ => rfl⟩

theorem Grows.trans (h : Grows s t) (k : Grows t u) : Grows s u :=
  ⟨h.le.trans k.le,fun i hi => (k.mem i (hi.trans h.le)).trans (h.mem i hi)⟩

theorem Segment.trans (h : Segment P s t) (k : Segment P t u) : Segment P s u := by
  induction h with
  | refl => exact k
  | cons e _ ih => exact .cons e (ih k)

theorem Segment.one (e : BitXHeap.step P s = .work 0 t) : Segment P s t := .cons e (.refl _)

theorem Rep.le {m : Heap} {n a : ℕ} {x : T} (h : Rep m n x a) : a ≤ n := by
  cases h with
  | nil => exact Nat.zero_le _
  | pair _ le _ _ => exact le

theorem Rep.mono {m m' : Heap} {n n' a : ℕ} {x : T} (h : Rep m n x a)
    (le : n ≤ n') (mem : ∀ i ≤ n, m' i = m i) : Rep m' n' x a := by
  induction h with
  | nil => exact .nil
  | @pair x y i pos hi _ _ lx ry =>
    refine .pair pos (hi.trans le) ?_ ?_ <;> rw [mem i hi]
    · exact lx
    · exact ry

theorem Rep.grow {x : T} {a : ℕ} (h : Rep s.mem s.top x a) (g : Grows s t) :
    Rep t.mem t.top x a := h.mono g.le g.mem

theorem Rep.pos {m : Heap} {n a : ℕ} {x y : T} (h : Rep m n (.pair x y) a) : 0 < a := by
  cases h; assumption

theorem Rep.left {m : Heap} {n a : ℕ} {x y : T} (h : Rep m n (.pair x y) a) :
    Rep m n x ((m a).link false) := by cases h; assumption

theorem Rep.right {m : Heap} {n a : ℕ} {x y : T} (h : Rep m n (.pair x y) a) :
    Rep m n y ((m a).link true) := by cases h; assumption

theorem Rep.zero {m : Heap} {n a : ℕ} (h : Rep m n .nil a) : a = 0 := by cases h; rfl

end BitXHeap.Tree
