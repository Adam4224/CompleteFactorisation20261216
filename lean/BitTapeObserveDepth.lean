module

public import BitYCost

@[expose] public section

/-! Finite observation of tree code. Both the current program and
environment may vary beyond the compared depth. This includes bodies
selected dynamically by an application. -/
namespace BitTape.Observe
open BitXCode (T)
open BitXHeap.Tree (Counted)
open BitYCost (Within Call)
set_option maxHeartbeats 1800000
variable {n d r : ℕ} {x y a b u v : T}

inductive Near : ℕ → T → T → Prop where
  | root (x y : T) : Near 0 x y
  | nil (d : ℕ) : Near (d+1) .nil .nil
  | node {d : ℕ} {a b x y : T} : Near d a x → Near d b y → Near (d+1) (.pair a b) (.pair x y)

theorem Near.same (x : T) (d : ℕ) : Near d x x := by
  induction d generalizing x with
  | zero => exact .root _ _
  | succ d ih => cases x with
    | nil => exact .nil _
    | pair a b => exact .node (ih a) (ih b)

theorem Near.le (h : Near n x y) (e : d≤n) : Near d x y := by
  induction h generalizing d with
  | root => rw [show d=0 by omega]; exact .root _ _
  | nil => cases d with
    | zero => exact .root _ _
    | succ => exact .nil _
  | node _ _ i j =>
    cases d with
    | zero => exact .root _ _
    | succ => exact .node (i (by omega)) (j (by omega))

theorem Near.parts (h : Near n (.pair a b) y) (pos : 0<n) :
    ∃ x z, y=.pair x z ∧ Near (n-1) a x ∧ Near (n-1) b z := by
  cases h with
  | root => omega
  | node i j => exact ⟨_,_,rfl,i,j⟩

theorem Near.empty (h : Near n .nil y) (pos : 0<n) : y=.nil := by
  cases h <;> first | rfl | omega

theorem Near.tag (h : Near n (.tag d) y) (e : d<n) : y=.tag d := by
  induction d generalizing n y with
  | zero => exact h.empty e
  | succ d ih =>
    obtain ⟨a,b,rfl,u,v⟩ := h.parts (by omega)
    rw [u.empty (by omega),ih v (by omega)]
    rfl

theorem Near.left (h : Near n x y) (e : d<n) : Near d x.left y.left := by
  cases h with
  | root => omega
  | nil => exact .same _ _
  | node l _ => exact l.le (by omega)

theorem Near.right (h : Near n x y) (e : d<n) : Near d x.right y.right := by
  cases h with
  | root => omega
  | nil => exact .same _ _
  | node _ r => exact r.le (by omega)

theorem Near.mk (h : Near d a x) (g : Near d b y) : Near d (.pair a b) (.pair x y) :=
  (Near.node h g).le (Nat.le_succ _)

theorem words {w t : List Bool} (e : w.take d=t.take d) : Near d (.bits w) (.bits t) := by
  induction d generalizing w t with
  | zero => exact .root _ _
  | succ d ih =>
    cases w <;> cases t <;> simp at e
    · exact .same _ _
    · obtain ⟨rfl,h⟩ := e
      exact .node (.same _ _) (ih h)

end BitTape.Observe
#print axioms BitTape.Observe.words
