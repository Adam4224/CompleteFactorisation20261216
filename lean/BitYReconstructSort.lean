module

public import BitXCodeListSort
public import BitYProbeCountRetry
public import BitYReconstructLists
import all Init.Data.List.Sort.Basic

@[expose] public section

/-! The common stable merge sort visit bound, as in BitYLastSort.
These receipts import the list interpreter and arithmetic directly so
they can also be used by reconstruction before mounting Public. -/
namespace BitYReconstruct.Sort
open BitXCode BitYCost BitYReconstruct
set_option maxHeartbeats 3200000
set_option maxRecDepth 21000

section Measure
variable {α : Type} {R : Rel α} {x : T} {xs : List α}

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

end Measure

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

def sortFee (W M d n : ℕ) := (2*M+80*W+600)*d*n+30

private theorem combine_fee {a b n m d : ℕ} (sum : a+b=n) (pos : 2≤n)
    (small : m≤n) (bits : n.size≤W) :
    measure n + 15*n.size + m*(15*W+70) + sortFee W M d a + sortFee W M d b +
      (2*M+100)*(a+b)+230 ≤ sortFee W M (d+1) n := by
  unfold measure sortFee
  have ub := Nat.mul_le_mul_right (15*W+70) small
  have w := Nat.mul_le_mul_left n bits
  have p := Nat.mul_le_mul_right W pos
  subst n
  nlinarith only [pos,ub,w,p,bits]

theorem sort_visits (h : Checks R le cmp M)
    {xs : List α} {x : T} (hx : RL R xs x) (cap : T)
    (d : ℕ) (len : xs.length ≤ 2^d) (bits : xs.length.size ≤ W) :
    ∃ z, Within sortListBody (SortFrame x cmp cap) z (sortFee W M d xs.length) ∧
      RL R (xs.mergeSort le) z := by
  match xs with
  | [] =>
    change x = .nil at hx
    subst x
    rw [List.mergeSort]
    exact ⟨_,(Within.no Within.arg.left Within.arg.left).mono (by unfold sortFee; omega),rfl⟩
  | [a] =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    change t = .nil at ht
    subst t
    rw [List.mergeSort]
    exact ⟨_,(Within.yes Within.arg.left (.no Within.arg.left.right Within.arg.left)).mono
      (by unfold sortFee; omega),_,_,rfl,hu,rfl⟩
  | a :: b :: xs =>
    let n := (a::b::xs).length
    let mid := (n+1)/2
    have p : 2≤n := by simp [n]
    change n≤2^d at len
    change n.size ≤ W at bits
    cases d with
    | zero => simp at len; omega
    | succ d =>
      rw [pow_succ] at len
      obtain ⟨u,_,rfl,hu,t⟩ := hx
      obtain ⟨v,r,rfl,hv,hr⟩ := t
      let x := T.pair u (.pair v r)
      have rep : RL R (a::b::xs) x := ⟨_,_,rfl,hu,_,_,rfl,hv,hr⟩
      let env := SortFrame x cmp cap
      have sm : mid≤n := by unfold mid; omega
      obtain ⟨left,right,split,hl,hr'⟩ := split_visits rep mid ((Nat.size_le_size sm).trans bits) env
      have tlen : ((a::b::xs).take mid).length=mid := List.length_take_of_le sm
      have dlen : ((a::b::xs).drop mid).length=n-mid := List.length_drop
      obtain ⟨l,el,rl⟩ := sort_visits h hl cap d (by rw [tlen]; unfold mid; omega)
        (by rw [tlen]; exact (Nat.size_le_size sm).trans bits)
      obtain ⟨q,eq,rq⟩ := sort_visits h hr' cap d (by rw [dlen]; unfold mid; omega)
        (by rw [dlen]; exact (Nat.size_le_size (Nat.sub_le n mid)).trans bits)
      obtain ⟨z,ez,rz⟩ := merge_visits h rl rq (.pair (.pair left right) (.pair sortCombine env))
      have count : Within (.app (.lam sizeOfListBody) (.fst .arg)) env (num n) (1+3+measure n+1) :=
        Within.app Within.lam (Within.left Within.arg) (size_run rep env)
      have cut : Within (.snd (.app succCode (.app (.lam sizeOfListBody) (.fst .arg)))) env
          (num mid) (measure n+15*n.size+12) := by
        obtain ⟨_,lim,c⟩ := BitYProbeCount.succ count
        exact (exact_cost (BitYArithmetic.half c)).mono (by omega)
      refine ⟨z,(Within.yes (Within.left .arg) (.yes (Within.right (Within.left .arg))
        (.app .lam (.app .lam (.mk cut (Within.left .arg)) split)
          (.app .lam (.mk (.app (Within.right .outer) (.mk (Within.left .arg)
              (Within.right (Within.left .outer))) el)
            (.mk (.app (Within.right .outer) (.mk (Within.right .arg)
              (Within.right (Within.left .outer))) eq) (Within.right (Within.left .outer)))) ez)))).mono ?_,?_⟩
      · simp only [List.length_mergeSort,tlen,dlen]
        refine le_trans ?_ (combine_fee (M:=M) (d:=d) (a:=mid) (b:=n-mid)
          (by omega) p sm bits)
        simp only [n] at *
        omega
      · rw [List.mergeSort]
        simpa only [List.MergeSort.Internal.splitInTwo_fst,List.MergeSort.Internal.splitInTwo_snd]
          using rz
termination_by d
decreasing_by all_goals omega

end BitYReconstruct.Sort

#print axioms BitYReconstruct.Sort.sort_visits
