module

public import BitYLastOrdered

@[expose] public section

/-! The emitted private-index filter. Each left tag triggers one
bounded list lookup. Right tags skip that lookup. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPublic (RRows)
open BitYFlag (RPivots)
open NativeMixedLedger (Archive)
open BitYProbeCount (access access_succ pred)
open LiteralSelectedRows (privateID)
variable {raw k : ℕ} {A : Archive raw k} {x y u ρ : T}

theorem fetch {α : Type} {R : Rel α} {xs : List α}
    (h : RL R xs x) (i : ℕ) (lt : i<xs.length) :
    ∃ v, R (xs.get ⟨i,lt⟩) v ∧ ∀ γ, Within getListBody
      (push (.pair x (num i)) getListBody γ) (.pair v .nil) (access i+20) := by
  induction i generalizing xs x with
  | zero =>
    cases xs with
    | nil => cases lt
    | cons a xs =>
      obtain ⟨_,_,rfl,h,_⟩ := h
      refine ⟨_,h,fun γ=>?_⟩
      rw [num_zero]
      exact (Within.yes Within.arg.left (Within.no Within.arg.right
        (Within.arg.left.left.mk .literal))).mono (by decide)
  | succ i ih =>
    cases xs with
    | nil => cases lt
    | cons a xs =>
      obtain ⟨_,_,rfl,_,ht⟩ := h
      obtain ⟨v,a,h⟩ := ih ht (Nat.lt_of_succ_lt_succ lt)
      refine ⟨v,a,fun γ=>?_⟩
      have le := access_succ i
      exact (Within.yes Within.arg.left (Within.positive Within.arg.right (Nat.succ_pos i)
        (Within.app Within.self (Within.arg.left.right.mk (pred Within.arg.right)) (h γ)))).mono
          (by omega)

noncomputable def lookupBody := YPrograms.code.LiteralSelectedRows.privateID.right.right.right.right

def RAbs (raw : ℕ) : Rel ℕ := fun n x => x=num n ∧ n<raw

theorem pickID (hx : RRows raw A.privateRows x) (y u ρ : T) :
    Select (RIndex A) (RAbs raw) (privateID A)
      (.pair lookupBody (put [num raw,num k,.pair x (.pair y u)]
        YPrograms.code.LiteralSelectedRows.privateID ρ)) (access A.privateRows.length+500) := by
  let e := put [num raw,num k,.pair x (.pair y u)]
    YPrograms.code.LiteralSelectedRows.privateID ρ
  rintro (i|i) _ ⟨t,rfl,r⟩
  · change t=num i.val at r
    subst t
    obtain ⟨_,⟨_,w,rfl,hr,_⟩,h⟩ := fetch hx i.val i.isLt
    change _ = num (A.privateRows.get i).1.val at hr
    subst_vars
    have call := within_eval% lookupBody at
      (push (.pair (.bit false) (num i.val)) lookupBody e) using [h]
    have le : access i.val ≤ access A.privateRows.length := Nat.mul_le_mul i.isLt.le
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size i.isLt.le)) _)
    exact ⟨_,Call.body (call.mono (by omega)),_,rfl,rfl,(A.privateRows.get i).1.isLt⟩
  · have call := within_eval% lookupBody at
      (push (.pair (.bit true) t) lookupBody e) using []
    exact ⟨_,Call.body (call.mono (by omega)),rfl⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.pickID
