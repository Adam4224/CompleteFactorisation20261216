module

public import BitYLastBackend
public import BitYPreRange

@[expose] public section

/-! Size, range, tagging and concatenation in the order used by
the literal private and pivot row selector. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPre (range_counted rangeCost)

variable {α β : Type} {R : Rel α} {S : Rel β} {x y f p ρ : T}
  {xs ys : List α} {n i : ℕ}

def measure (n : ℕ) := n*(15*n.size+16)+6

theorem size_run (rx : RL R xs x) (ρ : T) :
    Within sizeOfListBody (push x sizeOfListBody ρ) (num xs.length) (measure xs.length) := by
  unfold measure
  induction xs generalizing x with
  | nil =>
    change x=.nil at rx
    subst x
    exact (Within.arg.no .literal).mono (by simp)
  | cons a xs ih =>
    obtain ⟨v,y,rfl,_,hy⟩ := rx
    have arg : Within .arg (push (.pair v y) sizeOfListBody ρ) (.pair v y) 2 := .arg
    have d := Nat.size_le_size (show xs.length ≤ xs.length+1 by omega)
    have h := Nat.mul_le_mul_left xs.length
      (show 15*xs.length.size+16≤15*(xs.length+1).size+16 by omega)
    rw [List.length_cons,Nat.succ_mul xs.length]
    exact (arg.yes (BitYProbeCount.succ (Within.app Within.self arg.right (ih hy)))).mono (by omega)

theorem append_run (hx : RL R xs x) (hy : RL R ys y) (ρ : T) :
    ∃ v, Within listAppendBody (push (.pair x y) listAppendBody ρ) v
      (30*xs.length+10) ∧ RL R (xs++ys) v := by
  induction xs generalizing x with
  | nil =>
    change x=.nil at hx
    subst x
    exact ⟨_,(Within.no Within.arg.left Within.arg.right).mono (by simp),hy⟩
  | cons t ts ih =>
    obtain ⟨z,u,rfl,rz,ru⟩ := hx
    obtain ⟨v,c,r⟩ := ih ru
    have h := within_eval% listAppendBody at (push (.pair (.pair z u) y) listAppendBody ρ) using [c]
    exact ⟨_,h.mono (by simp; omega),_,_,rfl,rz,r⟩

theorem tag_run (b : Bool) (fn : α→β)
    (ok : ∀ a x,R a x→S (fn a) (.pair (.bit b) x)) (rx : RL R xs x) (ρ : T) :
    ∃ v, Within fsMapBody (push x fsMapBody (push (.pair (tagged b).right ρ) (.lam fsMapBody) ρ))
      v (30*xs.length+10) ∧ RL S (xs.map fn) v := by
  induction xs generalizing x with
  | nil =>
    change x=.nil at rx
    subst x
    exact ⟨_,(Within.no Within.arg .literal).mono (by simp),rfl⟩
  | cons t ts ih =>
    obtain ⟨z,u,rfl,rz,ru⟩ := rx
    obtain ⟨v,c,r⟩ := ih ru
    have h := within_eval% fsMapBody at
      (push (.pair z u) fsMapBody (push (.pair (tagged b).right ρ) (.lam fsMapBody) ρ)) using [c]
    exact ⟨_,h.mono (by simp; omega),_,_,rfl,ok _ _ rz,r⟩

def sideFee (n : ℕ) := measure n + rangeCost n + 30*n + 40

theorem side (b : Bool) (fn : Fin xs.length→β)
    (ok : ∀ a x,RF xs.length a x→S (fn a) (.pair (.bit b) x))
    (rx : RL R xs x) (a : Within p ρ x i) :
    ∃ v, Within ((fsMap.app (tagged b)).app (rangeCode.app (sizeOfListBody.lam.app p)))
      ρ v (i+sideFee xs.length) ∧ RL S ((List.finRange xs.length).map fn) v := by
  have len := Within.app .lam a (size_run rx ρ)
  have key := range_counted len
  obtain ⟨_,c,r⟩ := tag_run b fn ok (rep_finRange _ (nums_realized _)) ρ
  exact ⟨_,(Within.app (.app .lam .lam .lam) key c).mono
    (by rw [List.length_finRange]; unfold sideFee; omega),r⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.side
