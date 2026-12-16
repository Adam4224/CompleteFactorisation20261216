module

public import BitYPublicDescentRate
public import BitYLastSort

@[expose] public section

/-! The installed sort and strict scan on the child labels. Their
width and number are controlled by the reached factor list. -/
noncomputable section
namespace BitYPublic.Children
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open BitYSetup.Field (OutcomeR)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidReport (children)
open BitYDelayed (smaller delay)
open BitYFlagLaunch (first second)
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 4600000
variable {a b c d e f g x y z t u ρ η : T} {i j k n m q N K L : ℕ} {bits rest : List Bool}

open BitYLast.Backend (sort_visits sortFee Checks)
variable {W : ℕ} {xs : List ℕ}

def Small (W : ℕ) : Rel ℕ := fun n t => t=num n ∧ n.size ≤ W

theorem lt_test (W : ℕ) (ρ : T) :
    Checks (Small W) (fun a b=>decide (a<b)) (.pair ltCode.right ρ) (38*W+50) := by
  rintro a _ ⟨rfl,ha⟩ b _ ⟨rfl,_⟩
  let e := push (num b) ltCode.right.right (push (num a) ltCode.right ρ)
  have h := BitYArithmetic.compare_body (Frame (compareEntry false) e a b) a b false
  have c : Within ltCode.right.right e (.bit (decide (a<b))) (38*W+50) :=
    (Within.app .lam (Within.outer.left.mk Within.arg)
      (Within.app .lam (Within.arg.left.mk (Within.arg.right.mk .literal)) h)).mono (by omega)
  exact ⟨_,Call.body (Within.lam.mono (by omega)),Call.body c⟩

def compare := ((leCode.app (index 1)).app (index 0))
theorem le_test (W : ℕ) (ρ : T) :
    Checks (Small W) (fun a b=>decide (a≤b)) (.pair compare.lam ρ) (38*W+50) := by
  rintro a _ ⟨rfl,ha⟩ b _ ⟨rfl,_⟩
  let e := push (num b) compare (push (num a) compare.lam ρ)
  have h := BitYPre.le_apply (idx 1 (num a) (env:=e) rfl) (idx 0 (num b) (env:=e) rfl)
  exact ⟨_,Call.body (Within.lam.mono (by omega)),Call.body (h.mono (by omega))⟩

theorem scan {a : ℕ} (ha : Small W a x) (ht : RL (Small W) xs t) (ρ cap : T) :
    ∃ z, Within destutterBody (.pair (.pair x (.pair t (.pair ltCode.right ρ)))
      (.pair destutterBody cap)) z (xs.length*(76*W+200)+30) ∧
      RL RN (List.destutter' (· < ·) a xs) z := by
  induction xs generalizing a x t with
  | nil =>
    change t=.nil at ht
    subst t
    rw [List.destutter']
    exact ⟨_,(Within.no Within.arg.right.left (Within.arg.left.mk .literal)).mono (by simp),
      _,_,rfl,ha.1,rfl⟩
  | cons b xs ih =>
    obtain ⟨y,v,rfl,hb,hv⟩ := ht
    obtain ⟨g,r,s⟩ := lt_test W ρ a x ha b y hb
    dsimp only at s
    rw [List.destutter',List.length_cons,Nat.succ_mul xs.length]
    by_cases eq : a < b
    · rw [decide_eq_true eq] at s
      rw [ite_eq_left eq]
      obtain ⟨z,ez,hz⟩ := ih hb hv
      exact ⟨_,(Within.yes Within.arg.right.left
        (.yes (s.run (r.run Within.arg.right.right Within.arg.left) Within.arg.right.left.left)
          (.mk Within.arg.left (.app .self (.mk Within.arg.right.left.left
            (.mk Within.arg.right.left.right Within.arg.right.right)) ez)))).mono (by omega),
        _,_,rfl,ha.1,hz⟩
    · rw [decide_eq_false eq] at s
      rw [ite_eq_right eq]
      obtain ⟨z,ez,hz⟩ := ih ha hv
      exact ⟨_,(Within.yes Within.arg.right.left
        (.no (s.run (r.run Within.arg.right.right Within.arg.left) Within.arg.right.left.left)
          (.app .self (.mk Within.arg.left (.mk Within.arg.right.left.right Within.arg.right.right)) ez))).mono
            (by omega),hz⟩

def scanFee (W n : ℕ) := n*(76*W+200)+80

theorem scan_run (hx : RL (Small W) xs x) (h : Within a ρ x i) :
    ∃ z, Within (.app (.app destutterCode ltCode) a) ρ z (i+scanFee W xs.length) ∧
      RL RN (List.destutter (· < ·) xs) z := by
  cases xs with
  | nil =>
    obtain rfl := show x=.nil from hx
    exact ⟨_,(Within.app (.app .lam .lam .lam) h (.no .arg .literal)).mono (by unfold scanFee; omega),rfl⟩
  | cons b xs =>
    obtain ⟨y,t,rfl,hy,ht⟩ := hx
    let u := push (.pair y t) destutterCode.right.right (push (.pair ltCode.right ρ) destutterCode.right ρ)
    obtain ⟨z,hz,rz⟩ := scan hy ht ρ u
    have test := idx 1 (.pair ltCode.right ρ) (env:=u) rfl
    exact ⟨_,(Within.app (.app .lam .lam .lam) h (.yes .arg
      (.app .lam (.mk Within.arg.left (.mk Within.arg.right test)) hz))).mono
        (by unfold scanFee; rw [List.length_cons,Nat.succ_mul xs.length]; omega),rz⟩

end BitYPublic.Children
#print axioms BitYPublic.Children.scan_run
