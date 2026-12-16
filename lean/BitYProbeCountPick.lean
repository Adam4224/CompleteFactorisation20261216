module

public import BitYProbeCountSort
public import BitYProbeCountTicket

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible BitYPre
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000

def packProbe (p r : T) := T.pair p (.pair .nil (.pair r .nil))

def emitPos (p : ℕ) (a : List ℕ) (i : ℕ) :=
  maybe (fun r => packProbe (num p) (num r)) a[i]?

theorem seek (a : List ℕ) (i : ℕ) :
    T.right^[i] (valuesTree a) = valuesTree (a.drop i) := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases a with
    | nil =>
      have z := ih []
      rw [List.drop_nil] at z ⊢
      exact z
    | cons x a => exact ih a

def nonempty : T → Bool
  | .nil => false
  | .pair _ _ => true

theorem mark {S : Type} {e : S → T} {w : S → ℕ} {x : S → T} (h : Fast e w x) :
    Fast e w (fun s => .bit (nonempty (x s))) := by
  obtain ⟨p,_,hp,t⟩ := h
  refine ⟨.branch p (.literal .nil) (.literal (.bit true)),_,hp.add (.const 2),?_⟩
  intro s c
  have v := t s c
  dsimp only
  cases eq : x s with
  | nil =>
    rw [eq] at v
    exact Within.no v .literal
  | pair a b =>
    rw [eq] at v
    exact Within.yes v .literal

theorem emit_eq (p : ℕ) (a : List ℕ) (i : ℕ) :
    (if nonempty (T.right^[i] (valuesTree a)) then
      T.pair (packProbe (num p) (T.right^[i] (valuesTree a)).left) .nil
    else .nil) = emitPos p a i := by
  rw [seek]
  by_cases l : i < a.length
  · rw [List.drop_eq_getElem_cons l,emitPos,List.getElem?_eq_getElem l]
    rfl
  · rw [List.drop_eq_nil_of_le (le_of_not_gt l),emitPos,List.getElem?_eq_none (le_of_not_gt l)]
    rfl

variable {S : Type} {e : S → T} {w p d : S → ℕ} {a : S → List ℕ} {idx : ∀ s, Option (Fin (d s))}

theorem pick_exec (prime : Num e w p) (list : Fast e w (fun s => valuesTree (a s)))
    (small : Small w d) (iv : Fast e w (fun s => maybe (fun i : Fin (d s) => num i.val) (idx s))) :
    Fast e w (fun s => maybe (fun r => packProbe (num (p s)) (num r))
      ((idx s).bind (fun i => (a s)[i.val]?))) := by
  let j := fun s => ((idx s).map Fin.val).getD 0
  have size : Small w j := small.mono (fun s => by
    unfold j
    cases idx s with
    | none => exact Nat.zero_le _
    | some i => exact i.isLt.le)
  have i : Num e w j := Num.of_small size ((fstFast iv).output_eq (fun s => by
    unfold j
    cases idx s <;> rfl))
  have tail := dropFast list i size
  have yes := (prime.fast.pair ((Fast.const .nil).pair ((fstFast tail).pair (.const .nil)))).pair (.const .nil)
  have out := chooseBit (tagFast iv) (chooseBit (mark tail) yes (.const .nil)) (.const .nil)
  refine out.output_eq fun s => ?_
  dsimp only [j]
  rcases Option.eq_none_or_eq_some (idx s) with z | ⟨x,z⟩
  · simp only [z,Option.isSome_none,Bool.false_eq_true,ite_false]; rfl
  · simp only [z,Option.isSome_some,ite_true]
    exact emit_eq _ _ _

end BitYProbeCount
#print axioms BitYProbeCount.pick_exec
