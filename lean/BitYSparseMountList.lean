module

public import BitYSparseOrder

@[expose] public section

/-! Counted construction of the mounted sparse matrix. -/
namespace BitYSparseMount
open BitXCode BitYCost BitYSparseCode
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {α : Type} {m n i j w : ℕ} {x y ρ p q : T}

def appendBody : T :=
  .branch (.fst .arg) (.snd .arg)
    (.mk (.fst (.fst .arg)) (.app .self (.mk (.snd (.fst .arg)) (.snd .arg))))

theorem append_run (f : α→T) (xs ys : List α) (ρ : T) :
    Within appendBody (push (.pair (vec f xs) (vec f ys)) appendBody ρ)
      (vec f (xs++ys)) (xs.length*22+8) := by
  induction xs with
  | nil => exact (Within.no Within.arg.left Within.arg.right).mono (by simp)
  | cons a xs ih =>
    let e := push (.pair (.pair (f a) (vec f xs)) (vec f ys)) appendBody ρ
    have u : Within .arg e (.pair (.pair (f a) (vec f xs)) (vec f ys)) 2 := .arg
    exact (u.left.yes (u.left.left.mk (Within.app .self (u.left.right.mk u.right) ih))).mono
      (by rw [List.length_cons,Nat.succ_mul]; omega)

def flatBody : T :=
  .branch .arg .arg (.app (.lam appendBody) (.mk (.fst .arg) (.app .self (.snd .arg))))

theorem flat_run (f : α→T) (xs : List (List α)) (ρ : T) :
    Within flatBody (push (vec (vec f) xs) flatBody ρ)
      (vec f xs.flatten) (xs.flatten.length*22+xs.length*24+6) := by
  induction xs with
  | nil => exact (Within.no Within.arg Within.arg).mono (by simp)
  | cons a xs ih =>
    let e := push (.pair (vec f a) (vec (vec f) xs)) flatBody ρ
    have u : Within .arg e (.pair (vec f a) (vec (vec f) xs)) 2 := .arg
    have app := append_run f a xs.flatten e
    exact (u.yes (Within.app .lam (u.left.mk (Within.app .self u.right ih)) app)).mono
      (by rw [List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.succ_mul]; omega)

def lengthBody : T := .branch .arg (.literal .nil) (inc (.app .self (.snd .arg)))

theorem length_run (f : α→T) (xs : List α) (h : xs.length≤n) (ρ : T) :
    Within lengthBody (push (vec f xs) lengthBody ρ)
      (num xs.length) (n*(tick n+15)+5) := by
  suffices Within lengthBody (push (vec f xs) lengthBody ρ)
      (num xs.length) (xs.length*(tick n+15)+5) from
    this.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  induction xs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons a xs ih =>
    rw [List.length_cons] at h ⊢
    let e := push (.pair (f a) (vec f xs)) lengthBody ρ
    have u : Within .arg e (.pair (f a) (vec f xs)) 2 := .arg
    exact (u.yes (inc_eval (Within.app .self u.right (ih (by omega))) h)).mono
      (by rw [Nat.succ_mul]; omega)

end BitYSparseMount
set_option linter.hashCommand false in
#print axioms BitYSparseMount.length_run
