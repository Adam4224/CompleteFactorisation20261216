module

public import BitCantorPaidNode

@[expose] public section

/-! The actual paid genus walk advances through its reached cofactor tree.
An absent left result stops before the right child is entered. -/
namespace BitCantorPaidTree

open SmallFactorDispatcher
open SmallFactorStreamedTrials (Input thenRead transform)

set_option maxHeartbeats 2000000
attribute [local irreducible] BitCantorPaidNode.allowance BitCantorPaidNode.run

structure Receipt (α : Type*) where
  paid : ℕ
  out : Option (α × List Bool)

def ret (a : α) (tape : List Bool) : Receipt α := ⟨0,some (a,tape)⟩

def consume (r : Receipt α) (next : α → List Bool → Receipt β) : Receipt β :=
  match r.out with
  | none => ⟨r.paid,none⟩
  | some (v,tape) =>
    let tail := next v tape
    ⟨r.paid+tail.paid,tail.out⟩

def map (r : Receipt α) (f : α → β) : Receipt β :=
  consume r fun a tape => ret (f a) tape

theorem consume_out (r : Receipt α) (k : α → List Bool → Receipt β)
    (p : Input α) (next : α → Input β) (same : r.out = p tape)
    (tail : ∀ v w, (k v w).out = next v w) : (consume r k).out = thenRead p next tape := by
  unfold consume thenRead
  rw [← same]
  cases h : r.out with
  | none => simp only [h]
  | some got =>
    obtain ⟨v,w⟩ := got
    simpa only [h] using tail v w

theorem map_out (r : Receipt α) (f : α → β) (p : Input α) (same : r.out = p tape) :
    (map r f).out = transform p f tape :=
  consume_out r _ p _ same (fun _ _ => rfl)

theorem consume_bound (r : Receipt α) (next : α → List Bool → Receipt β) (p q : ℕ)
    (h : r.paid ≤ p) (k : ∀ v tape, (next v tape).paid ≤ q) : (consume r next).paid ≤ p+q := by
  unfold consume
  split
  · exact h.trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add h (k _ _)

theorem map_paid (r : Receipt α) (f : α → β) : (map r f).paid = r.paid := by
  unfold map consume
  split
  · rfl
  · exact Nat.add_zero _

abbrev Kids := (a : ℕ) → 0<a → List Bool → Receipt (SmallPart.Tree a)

def after {a : ℕ} (kid : Kids) : Outcome a → List Bool → Receipt (SmallPart.Tree a)
  | .one e, tape => ret (e ▸ SmallPart.Tree.one) tape
  | .prime hp, tape => ret (.prime a (checkedPrime hp)) tape
  | .exhausted h, tape => ret (.exhausted a h) tape
  | .divide d, tape =>
    consume (kid d.val (by have := d.property.1; omega) tape) fun l rest =>
      map (kid (a/d.val) (by have := (divideFacts d).1; omega) rest) (joined d l)
  | .compress p, tape => map (kid p.base (by have := p.base_ge; omega) tape) (powered p)

theorem after_eq {a : ℕ} (kid : Kids) (ref : (b : ℕ) → 0<b → Input (SmallPart.Tree b))
    (law : ∀ b hp w, (kid b hp w).out = ref b hp w) (o : Outcome a) (tape : List Bool) :
    (after kid o tape).out = SmallFactorStreamedWalk.afterInput ref o tape := by
  cases o with
  | one h => rfl
  | prime h => rfl
  | exhausted h => rfl
  | divide d =>
    simp only [after, SmallFactorStreamedWalk.afterInput]
    apply consume_out _ _ _ _ (law _ _ _)
    intro l w
    exact map_out _ _ _ (law _ _ _)
  | compress p => exact map_out _ _ _ (law _ _ _)

def fromNode {a : ℕ} (r : BitCantorPaidNode.Receipt a) : Receipt (Outcome a) :=
  ⟨r.paid,r.out⟩

private theorem fromNode_bound {a budget : ℕ} (r : BitCantorPaidNode.Receipt a) (h : r.paid ≤ budget) :
    (fromNode r).paid ≤ budget := h

private theorem fromNode_out {a : ℕ} (r : BitCantorPaidNode.Receipt a) :
    (fromNode r).out = r.out := rfl

def atNode (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ) (pos : 0<a)
    (tape : List Bool) : Receipt (Outcome a) :=
  fromNode (BitCantorPaidNode.run rh grh a y L pos (BitCantorPaidNode.allowance a y L) tape)

theorem atNode_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ) (pos : 0<a)
    (tape : List Bool) : (atNode rh grh a y L pos tape).paid ≤ BitCantorPaidNode.allowance a y L :=
  fromNode_bound _ (BitCantorPaidNode.budget_bound rh grh a y L pos (BitCantorPaidNode.allowance a y L) tape)

def walk (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L : ℕ) : ℕ → Kids
  | 0, a, pos, tape => ret (SmallFactorDispatcher.leaf a pos) tape
  | h+1, a, pos, tape =>
    if one : a=1 then ret (one ▸ SmallPart.Tree.one) tape
    else consume (atNode rh grh a y L pos tape) (after (walk rh grh y L h))

theorem walk_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L h a : ℕ) (pos : 0<a)
    (tape : List Bool) : (walk rh grh y L h a pos tape).out = SmallFactorStreamedWalk.execute rh grh y L h a pos tape := by
  induction h generalizing a tape with
  | zero => rfl
  | succ h ih =>
    rw [walk,SmallFactorStreamedWalk.execute]
    by_cases one : a=1
    · rw [dif_pos one,dif_pos one]
      rfl
    · rw [dif_neg one,dif_neg one]
      have nodeEq : (atNode rh grh a y L pos tape).out = SmallFactorStreamedWalk.node rh grh a y L pos tape :=
        (fromNode_out _).trans (BitCantorPaidNode.result_eq rh grh a y L pos (BitCantorPaidNode.allowance a y L) tape (Nat.le_refl _))
      exact consume_out (atNode rh grh a y L pos tape) _ (SmallFactorStreamedWalk.node rh grh a y L pos) _ nodeEq
        (fun o w => after_eq _ _ ih o w)

end BitCantorPaidTree

set_option linter.hashCommand false in
#print axioms BitCantorPaidTree.walk_eq
