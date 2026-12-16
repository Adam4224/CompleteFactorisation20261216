module

public import BitYFamily
public import BitYPublicData
public import BitYPrePrimitives
public import BitXCodeRec
public import BitXCodeListGet
public import BitXCodeListEnd
public import BitXCodeFinsetFilter
public import NativeMixedLedger

@[expose] public section

/-! Linear scans of the linked archive lists. Length counts and
finite indices are binary, so only their bit lengths enter the
per-entry charge. Appends traverse only the left operand. -/
noncomputable section
namespace BitYReconstructArchive
open BitXCode BitYCost BitYPre
open BitYPublic (RRows RRecords RPair RWord)
open NativeMixedLedger (Archive FieldSlot slotID slotID_injective)
open BitYFamily (slot)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
variable {raw k W K i j l n m : ℕ} {A : Archive raw k}
variable {x y z t f g u v ρ P Q : T}
variable {α : Type} {R : Rel α} {xs ys : List α}

def unitCost (w : ℕ) := 1000*(w+2)
def stride (w : ℕ) := 30*w+120
def lengthCode (x : T) := sizeOfListBody.lam.app x
def getCode (x i : T) := (getListBody.lam.app (x.mk i)).fst
def appendCode (x y : T) := listAppendBody.lam.app (x.mk y)

theorem length_loop (h : RL R xs x) (w : xs.length.size ≤ W) (ρ : T) :
    Within sizeOfListBody (.pair x (.pair sizeOfListBody ρ)) (num xs.length)
      (stride W*xs.length+10) := by
  induction xs generalizing x with
  | nil =>
    change x=.nil at h
    subst x
    exact (Within.no Within.arg .literal).mono (by simp)
  | cons a xs ih =>
    obtain ⟨v,t,rfl,_,h⟩ := h
    rw [List.length_cons] at w ⊢
    have w' := (Nat.size_le_size (Nat.le_succ xs.length)).trans w
    have arg := Within.arg (x:=T.pair v t) (f:=T.pair sizeOfListBody ρ)
    have step := succ_apply (Within.app Within.self arg.right (ih h w'))
    exact (Within.yes arg step).mono (by rw [Nat.mul_succ]; unfold stride; omega)

theorem length_run (h : RL R xs x) (v : Within P ρ x i) :
    Within (lengthCode P) ρ (num xs.length) (i+unitCost xs.length.size*(xs.length+1)) := by
  have z := Within.app .lam v (length_loop h le_rfl ρ)
  have l := Nat.mul_le_mul_right xs.length
    (show stride xs.length.size ≤ unitCost xs.length.size by unfold stride unitCost; omega)
  exact z.mono (by rw [Nat.mul_succ]; unfold unitCost at *; omega)

theorem pred (v : Within P ρ (num n) i) :
    Within (predCode.app P) ρ (num (n-1)) (i+15*n.size+6) := by
  obtain ⟨_,l,h⟩ := v
  exact Within.mono (BitYArithmetic.pred_counted h) (by omega)

theorem get_loop (h : RL R xs x) (w : xs.length.size ≤ W) (ρ : T) (i : Fin xs.length) :
    ∃ v, Within getListBody (.pair (.pair x (num i.val)) (.pair getListBody ρ))
      (.pair v .nil) (stride W*i.val+30) ∧ R (xs.get i) v := by
  induction xs generalizing x with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    obtain ⟨v,t,rfl,hv,ht⟩ := h
    rw [List.length_cons] at w
    let z := fun n => Within.arg (x:=T.pair (T.pair v t) (num n)) (f:=.pair getListBody ρ)
    cases i using Fin.cases with
    | zero =>
      have u := z 0
      exact ⟨v,(Within.yes u.left (Within.no u.right (Within.mk u.left.left .literal))).mono
        (by simp),hv⟩
    | succ i =>
      obtain ⟨y,r,ok⟩ := ih ht ((Nat.size_le_size (Nat.le_succ _)).trans w) i
      have u := z (i.val+1)
      have j := pred u.right
      rw [Nat.add_sub_cancel] at j
      have q := Within.app Within.self (Within.mk u.left.right j) r
      have sw := (Nat.size_le_size (show i.val+1 ≤ xs.length+1 by omega)).trans w
      exact ⟨y,(Within.yes u.left (Within.positive u.right (by omega) q)).mono (by
        rw [Fin.val_succ,Nat.mul_succ]; unfold stride; omega),ok⟩

theorem get_run (h : RL R xs x) (w : xs.length.size ≤ W) (r : Fin xs.length)
    (a : Within P ρ x i) (b : Within Q ρ (num r.val) j) :
    ∃ v, Within (getCode P Q) ρ v (i+j+stride W*xs.length+50) ∧ R (xs.get r) v := by
  obtain ⟨v,k,l⟩ := get_loop h w ρ r
  have bnd := Nat.mul_le_mul_left (stride W) r.isLt.le
  exact ⟨v,((Within.app .lam (.mk a b) k).left).mono (by omega),l⟩

theorem append_loop (a : RL R xs x) (b : RL R ys y) (ρ : T) :
    ∃ v, Within listAppendBody (.pair (.pair x y) (.pair listAppendBody ρ))
      v (30*xs.length+10) ∧ RL R (xs++ys) v := by
  induction xs generalizing x with
  | nil =>
    change x=.nil at a
    subst x
    exact ⟨y,(Within.no Within.arg.left Within.arg.right).mono (by simp),b⟩
  | cons f xs ih =>
    obtain ⟨v,t,rfl,hv,ht⟩ := a
    obtain ⟨u,z,ok⟩ := ih ht
    have arg := Within.arg (x:=T.pair (.pair v t) y) (f:=.pair listAppendBody ρ)
    have rec' := Within.app Within.self (Within.mk arg.left.right arg.right) z
    exact ⟨_,(Within.yes arg.left (Within.mk arg.left.left rec')).mono (by rw [List.length_cons]; omega),
      _,_,rfl,hv,ok⟩

theorem append_run (a : RL R xs x) (b : RL R ys y)
    (u : Within P ρ x i) (v : Within Q ρ y j) :
    ∃ t, Within (appendCode P Q) ρ t (i+j+30*xs.length+20) ∧ RL R (xs++ys) t := by
  obtain ⟨t,h,ok⟩ := append_loop a b ρ
  exact ⟨t,(Within.app .lam (.mk u v) h).mono (by omega),ok⟩

end BitYReconstructArchive
#print axioms BitYReconstructArchive.get_run
#print axioms BitYReconstructArchive.append_run
