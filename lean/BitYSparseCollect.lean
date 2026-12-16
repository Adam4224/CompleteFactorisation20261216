module

public import BitYSparseRow

@[expose] public section

/-! Split a list of completed receipts. Each returned value is retained
once, and the price sum is computed during the same traversal. -/
namespace BitYSparseCode
open BitXCode BitYCost
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
variable {α : Type} {R : Rel α} {x : T} {B : ℕ}

def Cell (R : Rel α) : Rel (α×ℕ) := fun p x=>∃ z,x=paid z p.2 ∧ R p.1 z

def total (xs : List (α×ℕ)) := (xs.map Prod.snd).sum+4*xs.length

theorem total_cons (x : α×ℕ) (xs : List (α×ℕ)) :
    total (x::xs)=x.2+total xs+4 := by
  simp only [total,List.map_cons,List.sum_cons,List.length_cons]
  omega

def collectMore : T :=
  .mk (.mk (.fst (.fst (index 1))) (.fst .arg))
    (plus (plus (.fst (.snd (.fst (index 1)))) (.snd .arg)) (lit 4))

def collect : T :=
  .branch .arg (.literal (.pair .nil (num 0)))
    (.app (.lam collectMore) (.app .self (.snd .arg)))

def collectStep (B : ℕ) := 94*B.size+320

theorem collect_eval {xs : List (α×ℕ)} (h : RL (Cell R) xs x) (room : total xs≤B) (ρ : T) :
    ∃ y,Within collect (.pair x (.pair collect ρ)) (.pair y (num (total xs)))
      (xs.length*collectStep B+4) ∧ RL R (xs.map Prod.fst) y := by
  induction xs generalizing x with
  | nil =>
    change x=.nil at h
    subst x
    rw [List.length_nil,zero_mul]
    exact ⟨.nil,Within.arg.no .literal,rfl⟩
  | cons a xs ih =>
    obtain ⟨s,t,rfl,⟨z,rfl,hz⟩,ht⟩ := h
    rw [total_cons] at room
    obtain ⟨y,ev,hy⟩ := ih ht (by omega)
    let arg := T.pair (paid z a.2) t
    let env := T.pair (.pair y (num (total xs))) (.pair collectMore (.pair arg (.pair collect ρ)))
    have e := idx 1 arg (env:=env) rfl
    have recCall := Within.self.app (Within.arg (x:=arg)).right ev
    have v := Within.arg (x:=.pair y (num (total xs))) (f:=.pair collectMore (.pair arg (.pair collect ρ)))
    have m := plus_eval (plus_eval e.left.snd.fst v.right) (Within.literal (y:=num 4))
    have a1 := Nat.size_le_size (show a.2≤B by omega)
    have a2 := Nat.size_le_size (show total xs≤B by omega)
    have a3 := Nat.size_le_size (show a.2+total xs≤B by omega)
    refine ⟨.pair z y,?_,⟨_,_,rfl,hz,hy⟩⟩
    rw [List.length_cons,Nat.succ_mul,total_cons]
    apply (Within.arg.yes (Within.lam.app recCall ((e.left.fst.mk v.left).mk m))).mono
    rw [show Nat.size 4=3 by decide]
    unfold collectStep
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.collect_eval
