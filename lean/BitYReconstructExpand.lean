module

public import BitYReconstructWordSupport
public import BitYPublicData

@[expose] public section

/-! Emit only the two point coordinates used by the two products.
At multiplicity zero even the traversal of the word is skipped. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost
open BitYPublic (RAtom RWord RRecords)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open LiteralPhysicalFieldData (atomWord copies)
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run width mulTicks scaleRun productRun)
open BitPublicBackendClock (atomsRun productsOn)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {x y z ρ u t r : T} {A B i j k l n : ℕ}

def coordTree (a : Atom) := T.pair (num a.point.1) (num a.point.2)
def extendLoop : T :=
  .branch .arg T.outer.snd (.mk T.outer.fst (.app .self (pred .arg)))

theorem extend_counted (a : Atom) (ys : List Atom) (n B : ℕ) (fit : n.size≤B) :
    Within extendLoop (push (num n) extendLoop (.pair (coordTree a) (listTree coordTree ys)))
      (listTree coordTree (List.replicate n a ++ ys)) (n*(15*B+24)+8) := by
  induction n with
  | zero =>
    rw [num_zero]
    exact (Within.no Within.arg Within.outer.snd).mono (by simp)
  | succ n ih =>
    let e := push (num (n+1)) extendLoop (.pair (coordTree a) (listTree coordTree ys))
    have q : Within .arg e (num (n+1)) 2 := Within.arg
    have step := pred_apply q
    rw [Nat.add_sub_cancel] at step
    have tail := Within.app Within.self step (ih ((Nat.size_le_size (Nat.le_succ n)).trans fit))
    rw [List.replicate_succ,List.cons_append]
    refine (Within.positive (a:=.snd .outer) q (Nat.succ_pos n)
      (Within.mk Within.outer.fst tail)).mono ?_
    rw [Nat.succ_mul n (15*B+24)]
    omega

def expand (n : ℕ) (xs : List Atom) := (xs.map (List.replicate n)).flatten
theorem expand_zero (xs : List Atom) : expand 0 xs = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa only [expand,List.map_cons,List.flatten_cons,List.replicate_zero,List.nil_append] using ih

def expandLoop : T :=
  .branch T.outer.fst T.outer.snd
    (.branch .arg T.outer.snd (.app (.mk (.literal extendLoop)
      (.mk T.arg.fst.snd.fst (.app .self T.arg.snd))) T.outer.fst))

theorem expand_counted (n B : ℕ) (xs ys : List Atom) (rep : RWord xs x)
    (fit : (expand n xs).length.size≤B) :
    Within expandLoop (push x expandLoop (.pair (num n) (listTree coordTree ys)))
      (listTree coordTree (expand n xs ++ ys)) ((expand n xs).length*(15*B+100)+20) := by
  by_cases zero : n=0
  · subst n
    rw [expand_zero,num_zero]
    exact (Within.no Within.outer.fst Within.outer.snd).mono (by simp)
  have pos := Nat.pos_of_ne_zero zero
  induction xs generalizing x with
  | nil =>
    change x=.nil at rep
    subst x
    exact (Within.positive Within.outer.fst pos (Within.no Within.arg Within.outer.snd)).mono
      (by simp [expand])
  | cons a xs ih =>
    obtain ⟨v,w,rfl,ha,hw⟩ := rep
    obtain ⟨_,_,eq,rfl,rfl⟩ := ha.2.1
    let e := push (T.pair v w) expandLoop (.pair (num n) (listTree coordTree ys))
    have h : Within .arg e (.pair v w) 2 := .arg
    have point : Within T.arg.fst.snd.fst e (coordTree a) 5 := by
      unfold coordTree
      rw [←eq]
      exact h.fst.snd.fst
    have inc : expand n (a::xs) = List.replicate n a ++ expand n xs := rfl
    rw [inc,List.length_append,List.length_replicate] at fit
    have small := (Nat.size_le_size (Nat.le_add_left (expand n xs).length n)).trans fit
    have tail := Within.app Within.self h.snd (ih hw small)
    have m : Within T.outer.fst e (num n) 4 := Within.outer.fst
    have run := Within.app (Within.mk .literal (point.mk tail)) m
      (extend_counted a (expand n xs ++ ys) n B ((Nat.size_le_size (Nat.le_add_right _ _)).trans fit))
    rw [inc,List.append_assoc,List.length_append,List.length_replicate]
    refine (Within.positive m pos (h.yes run)).mono ?_
    rw [Nat.add_mul n _ _, Nat.mul_add n (15*B) 24,Nat.mul_add n (15*B) 100]
    omega

end BitYReconstruct
#print axioms BitYReconstruct.expand_counted
