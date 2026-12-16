module

public import BitYLastOrder
import all Init.Data.List.Sort.Basic

@[expose] public section

/-! Price the stable list merge and prefix split in the installed sort.
The comparator receipt includes both curried applications. -/
namespace BitYLast.Backend
open BitXCode BitYCost
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {α : Type} {R : Rel α} {cmp : T} {le : α → α → Bool} {W M : ℕ}

def Checks (R : Rel α) (le : α → α → Bool) (cmp : T) (M : ℕ) :=
  ∀ a u, R a u → ∀ b v, R b v →
    ∃ f, Call cmp u f M ∧ Call f v (.bit (le a b)) M

theorem merge_visits (h : Checks R le cmp M)
    {xs ys : List α} {x y : T} (hx : RL R xs x) (hy : RL R ys y) (cap : T) :
    ∃ z, Within mergeListBody (.pair (.pair x (.pair y cmp)) (.pair mergeListBody cap)) z
        ((2*M+100)*(xs.length+ys.length)+30) ∧
      RL R (xs.merge ys le) z := by
  match xs with
  | [] =>
    change x = .nil at hx
    subst x
    rw [List.nil_merge]
    exact ⟨y,(Within.no (Within.left .arg) (Within.left (Within.right .arg))).mono (by omega),hy⟩
  | a :: xs =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    match ys with
    | [] =>
      change y = .nil at hy
      subst y
      rw [List.merge_right]
      exact ⟨_,(Within.yes (Within.left .arg) (.no (Within.left (Within.right .arg)) (Within.left .arg))).mono (by omega),
        _,_,rfl,hu,ht⟩
    | b :: ys =>
      obtain ⟨v,r,rfl,hv,hr⟩ := hy
      obtain ⟨f,ef,eb⟩ := h a u hu b v hv
      rw [List.merge]
      cases e : le a b <;> rw [e] at eb
      · obtain ⟨w,ew,hw⟩ := merge_visits h
          (xs := a::xs) (x := .pair u t) ⟨u,t,rfl,hu,ht⟩ hr cap
        exact ⟨_,(Within.yes (Within.left .arg) (.yes (Within.left (Within.right .arg))
          (.no (eb.run (ef.run (Within.right (Within.right .arg)) (Within.left (Within.left .arg)))
            (Within.left (Within.left (Within.right .arg))))
            (.mk (Within.left (Within.left (Within.right .arg)))
              (.app .self (.mk (Within.left .arg) (.mk (Within.right (Within.left (Within.right .arg)))
                (Within.right (Within.right .arg)))) ew))))).mono (by
                simp only [List.length_cons]; ring_nf; omega),v,w,rfl,hv,hw⟩
      · obtain ⟨w,ew,hw⟩ := merge_visits h ht
          (ys := b::ys) (y := .pair v r) ⟨v,r,rfl,hv,hr⟩ cap
        exact ⟨_,(Within.yes (Within.left .arg) (.yes (Within.left (Within.right .arg))
          (.yes (eb.run (ef.run (Within.right (Within.right .arg)) (Within.left (Within.left .arg)))
            (Within.left (Within.left (Within.right .arg))))
            (.mk (Within.left (Within.left .arg))
              (.app .self (.mk (Within.right (Within.left .arg)) (Within.right .arg)) ew))))).mono (by
                simp only [List.length_cons]; ring_nf; omega),
          u,w,rfl,hu,hw⟩
termination_by xs.length + ys.length
decreasing_by all_goals simp only [List.length_cons]; omega

theorem split_visits {xs : List α} {x : T}
    (r : RL R xs x) (n : ℕ) (lim : n.size ≤ W) (cap : T) :
    ∃ a b, Within splitListBody (.pair (.pair (num n) x) (.pair splitListBody cap)) (.pair a b)
      (n*(15*W+70)+20) ∧
      RL R (xs.take n) a ∧ RL R (xs.drop n) b := by
  induction n generalizing xs x with
  | zero =>
    rw [num_zero]
    exact ⟨_,_,(Within.no (Within.left .arg) (.mk .literal (Within.right .arg))).mono (by omega),rfl,r⟩
  | succ n ih =>
    have pos := Nat.succ_pos n
    cases xs with
    | nil =>
      change x = .nil at r
      subst x
      exact ⟨_,_,(Within.positive (Within.left .arg) pos (.no (Within.right .arg)
        (.mk .literal (Within.right .arg)))).mono (by omega),rfl,rfl⟩
    | cons y ys =>
      obtain ⟨v,w,rfl,hv,hw⟩ := r
      obtain ⟨a,b,ev,ha,hb⟩ := ih hw ((Nat.size_le_size (Nat.le_succ n)).trans lim)
      have dec {c : T} : Within (.app predCode (.fst .arg))
          (.pair (.pair (num (n+1)) (.pair v w)) c) (num n) (3+15*(n+1).size+6) := by
        exact BitYProbeCount.pred (Within.left (Within.arg (x:=.pair (num (n+1)) (.pair v w)) (f:=c)))
      rw [List.take_succ_cons,List.drop_succ_cons]
      exact ⟨_,_,(Within.positive (Within.left .arg) pos (.yes (Within.right .arg)
        (.app .lam (.app .self (.mk dec (Within.right (Within.right .arg))) ev)
          (.mk (.mk (Within.left (Within.right (Within.left .outer))) (Within.left .arg)) (Within.right .arg))))).mono (by rw [Nat.succ_mul n]; omega),
        ⟨v,a,rfl,hv,ha⟩,hb⟩

end BitYLast.Backend
#print axioms BitYLast.Backend.merge_visits
#print axioms BitYLast.Backend.split_visits
