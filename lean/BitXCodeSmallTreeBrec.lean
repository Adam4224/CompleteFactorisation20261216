module

public import BitXCodeSmallTreeRec

@[expose] public section

/-! Indexed course-of-values recursion. Only the two child histories of
a split or the one predecessor history of a power are assembled. Each
history is bound once, even when read by multiple projections. -/
namespace BitXCode
set_option autoImplicit false
open SmallPart
universe u

variable {M : ∀ n, SmallPart.Tree n → Sort u}

abbrev RTHandler (Q : ∀ n t, Rel (M n t)) :=
  Arrow RN (fun n => Arrow (RT n) (fun t => Arrow (RTBelow Q n t) (fun _ => Q n t)))

def treeChildren : T :=
  let t := T.snd .arg
  let tag := T.fst t
  let left := T.fst (.snd t)
  let right := T.snd (.snd t)
  let none := T.literal .nil
  .branch t none (.branch tag none (.branch (.snd tag) none
    (.branch (.snd (.snd tag)) (.mk (.app .self left) (.app .self right)) (.app .self left))))

def treeBrecBody : T :=
  let handler := T.app (.app (.app (index 2) (.fst (index 1))) (.snd (index 1))) .arg
  .app (.lam (.mk handler .arg)) treeChildren

def treeBrecCall : T := .app (.lam treeBrecBody) (.mk (index 2) (index 1))
def treeBrecGoCode : T := .lam (.lam (.lam treeBrecCall))
def treeBrecCode : T := .lam (.lam (.lam (.fst treeBrecCall)))

abbrev TFrame (n : ℕ) (t : SmallPart.Tree n) (v cap : T) :=
  T.pair (.pair (num n) (smallTree t)) (.pair treeBrecBody (.pair v cap))

theorem treeBrec_loop (Q : ∀ n t, Rel (M n t)) (cap : T)
    {n : ℕ} (t : SmallPart.Tree n) (f : ∀ n t, @Tree.below M n t → M n t)
    (v : T) (hf : RTHandler Q f v) :
    Realizes (RPP (Q n t) (RTBelow Q n t)) (@Tree.brecOn.go M n t f)
      treeBrecBody (TFrame n t v cap) := by
  have bind {n : ℕ} (t : SmallPart.Tree n) (hist : @Tree.below M n t) {w : T}
      (ew : Eval treeChildren (TFrame n t v cap) w) (hw : RTBelow Q n t hist w) :
      Realizes (RPP (Q n t) (RTBelow Q n t)) ⟨f n t hist,hist⟩ treeBrecBody
        (TFrame n t v cap) := by
    obtain ⟨_,en,hn⟩ := hf n (num n) rfl
    obtain ⟨_,et,ht⟩ := hn t (smallTree t) rfl
    obtain ⟨y,ey,hy⟩ := ht hist w hw
    exact ⟨_,.app .lam ew (.mk (ey.run
      (et.run (en.run (lookup_frame 2 v rfl) (Eval.left (lookup_frame 1 _ rfl)))
        (Eval.right (lookup_frame 1 _ rfl))) .arg) .arg),y,w,rfl,hy,hw⟩
  induction t with
  | one => exact bind .one .unit (.no (Eval.right .arg) .literal) rfl
  | prime a h =>
    exact bind (.prime a h) .unit
      (.yes (Eval.right .arg) (.no (Eval.left (Eval.right .arg)) .literal)) rfl
  | exhausted a h =>
    exact bind (.exhausted a h) .unit
      (.yes (Eval.right .arg) (.yes (Eval.left (Eval.right .arg))
        (.no (Eval.right (Eval.left (Eval.right .arg))) .literal))) rfl
  | @split a b ha hb l r il ir =>
    obtain ⟨x,ex,hx⟩ := il
    obtain ⟨y,ey,hy⟩ := ir
    refine bind (.split ha hb l r) ⟨@Tree.brecOn.go M a l f,@Tree.brecOn.go M b r f⟩
      (w := .pair x y) ?_ ⟨x,y,rfl,hx,hy⟩
    exact .yes (Eval.right .arg) (.yes (Eval.left (Eval.right .arg))
      (.yes (Eval.right (Eval.left (Eval.right .arg)))
        (.no (Eval.right (Eval.right (Eval.left (Eval.right .arg))))
          (.mk (.app .self (Eval.left (Eval.right (Eval.right .arg))) ex)
            (.app .self (Eval.right (Eval.right (Eval.right .arg))) ey)))))
  | @power a t k ih =>
    obtain ⟨x,ex,hx⟩ := ih
    refine bind (.power t k) (@Tree.brecOn.go M a t f) (w := x) ?_ hx
    exact .yes (Eval.right .arg) (.yes (Eval.left (Eval.right .arg))
      (.yes (Eval.right (Eval.left (Eval.right .arg)))
        (.yes (Eval.right (Eval.right (Eval.left (Eval.right .arg))))
          (.app .self (Eval.left (Eval.right (Eval.right .arg))) ex))))

theorem tree_brecGo (Q : ∀ n t, Rel (M n t)) (ρ : T) :
    Realizes (Arrow RN (fun n => Arrow (RT n) (fun t =>
      Arrow (RTHandler Q) (fun _ => RPP (Q n t) (RTBelow Q n t)))))
      (@Tree.brecOn.go M) treeBrecGoCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro t _ rfl
  apply Realizes.lam
  intro f v hv
  obtain ⟨x,ex,hx⟩ := treeBrec_loop Q _ t f v hv
  exact ⟨x,.app .lam (.mk (lookup_frame 2 _ rfl) (lookup_frame 1 _ rfl)) ex,hx⟩

theorem tree_brec (Q : ∀ n t, Rel (M n t)) (ρ : T) :
    Realizes (Arrow RN (fun n => Arrow (RT n) (fun t =>
      Arrow (RTHandler Q) (fun _ => Q n t))))
      (@Tree.brecOn M) treeBrecCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro t _ rfl
  apply Realizes.lam
  intro f v hv
  obtain ⟨_,ex,x,y,rfl,hx,_⟩ := treeBrec_loop Q _ t f v hv
  exact ⟨x,Eval.left (.app .lam (.mk (lookup_frame 2 _ rfl) (lookup_frame 1 _ rfl)) ex),hx⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.tree_brec
