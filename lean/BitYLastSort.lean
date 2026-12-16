module

public import BitYLastMerge
import all Init.Data.List.Sort.Basic

@[expose] public section

/-! The real split, two recursive calls and stable merge cost a linear
number of width-dependent visits at each binary level. -/
namespace BitYLast.Backend
open BitXCode BitYCost
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {α : Type} {R : Rel α} {cmp : T} {le : α → α → Bool} {W M : ℕ}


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

end BitYLast.Backend
#print axioms BitYLast.Backend.sort_visits
