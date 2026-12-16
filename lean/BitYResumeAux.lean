module

public import BitYSetupRecords
public import BitXCodeListGet

@[expose] public section

/-! A bounded index into a stored linked list. The price uses the
requested index and is independent of the fields of each record. -/
namespace BitYResume
open BitXCode BitYCost 
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7400000

open BitYProbeCount (access access_succ pred)

theorem at_index {α : Type} {R : BitXCode.Rel α} {xs : List α} {x : T}
    (hl : RL R xs x) (j : ℕ) (hj : j < xs.length) (γ : T) :
    ∃ u, Within getListBody (.pair (.pair x (num j)) (.pair getListBody γ)) u (access j+20) := by
  induction j generalizing xs x with
  | zero =>
    cases xs with
    | nil => cases hj
    | cons a xs =>
      obtain ⟨x,t,rfl,_,_⟩ := hl
      rw [num_zero]
      exact ⟨_,(Within.yes Within.arg.left (Within.no Within.arg.right
        (Within.arg.left.left.mk .literal))).mono (by decide)⟩
  | succ j ih =>
    cases xs with
    | nil => cases hj
    | cons a xs =>
      obtain ⟨x,t,rfl,_,ht⟩ := hl
      obtain ⟨u,h⟩ := ih ht (Nat.lt_of_succ_lt_succ hj)
      have le := access_succ j
      exact ⟨u,(Within.yes Within.arg.left (Within.positive Within.arg.right (Nat.succ_pos j)
        (Within.app Within.self (Within.arg.left.right.mk (pred Within.arg.right)) h))).mono
          (by omega)⟩

theorem lookup {α : Type} {R : BitXCode.Rel α} {xs : List α} {x : T}
    (hl : RL R xs x) (j : ℕ) (hj : j < xs.length) (γ : T) :
    ∃ u, Within getListCall (.pair (num j) (.pair (.fst getListCall)
      (.pair x (.pair (.lam (.fst getListCall)) γ)))) u (access xs.length+32) := by
  obtain ⟨u,h⟩ := at_index hl j hj
    (.pair (num j) (.pair (.fst getListCall) (.pair x (.pair (.lam (.fst getListCall)) γ))))
  have le : access j ≤ access xs.length := Nat.mul_le_mul hj.le
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size hj.le)) _)
  exact ⟨u,(Within.app .lam (Within.outer.left.mk .arg) h).mono (by omega)⟩

end
end BitYResume
#print axioms BitYResume.lookup
