module

public import BitTapeModUpdate
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! A fixed-width modular subtraction carries both the raw difference
and its correction by the modulus until the final borrow is known. -/
namespace BitTape.Mod.Sub
open BitXHeap (value encode sub subDigit)
open BitTape.Rect (addDigit sumBits)


def fixedAdd (carry : Bool) (x n : List Bool) : List Bool :=
  (sumBits true carry x n).take x.length

theorem fixedAdd_length (carry : Bool) (x n : List Bool) (width : x.length=n.length) :
    (fixedAdd carry x n).length=x.length := by
  simp [fixedAdd,Rect.sum_length _ _ _ _ width]

theorem take_mod (x : List Bool) (w : ℕ) (fit : w≤x.length) :
    value (x.take w)=value x%2^w := by
  have hx : (x.take w).length=w := by simp [fit]
  have bound := BitXHeap.value_bound (x.take w)
  rw [hx] at bound
  conv_rhs => rw [←List.take_append_drop w x,BitXHeap.value_append,hx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]

theorem fixedAdd_value (carry : Bool) (x n : List Bool) (width : x.length=n.length) :
    value (fixedAdd carry x n) = (value x+value n+carry.toNat)%2^x.length := by
  rw [fixedAdd,take_mod,Rect.sum_value true carry x n width]
  · rfl
  · rw [Rect.sum_length true carry x n width]
    omega

def result (x y n : List Bool) : List Bool :=
  let z := sub x y false
  if z.2 then fixedAdd false z.1 n else z.1

def diff (N a b : ℕ) : ℕ := if b≤a then a-b else N+a-b

theorem diff_lt {N a b : ℕ} (ha : a<N) (hb : b<N) : diff N a b<N := by
  unfold diff
  split <;> omega

theorem result_length (x y n : List Bool) (w : x.length=n.length) :
    (result x y n).length=x.length := by
  unfold result
  dsimp only
  split
  · rw [fixedAdd_length,BitXHeap.sub_length]; simpa
  · exact BitXHeap.sub_length x y false

theorem result_value (x y n : List Bool) (wy : x.length=y.length) (wn : x.length=n.length)
    (hy : value y<value n) :
    value (result x y n) = diff (value n) (value x) (value y) := by
  unfold result diff
  dsimp only
  by_cases order : value y≤value x
  · have no : (sub x y false).2 ≠ true :=
      mt (BitXHeap.sub_borrow x y wy.symm.le).mp (not_lt.mpr order)
    rw [ite_eq_right no,ite_eq_left order,BitXHeap.sub_value x y wy.symm.le order]
  · have yes := (BitXHeap.sub_borrow x y wy.symm.le).mpr (Nat.lt_of_not_ge order)
    have e := BitXHeap.sub_eq x y false wy.symm.le
    simp only [yes,Bool.toNat_true,Bool.toNat_false,mul_one,add_zero] at e
    have lim := BitXHeap.value_bound n
    rw [←wn] at lim
    have shifted : value (sub x y false).1+value n = (value n+value x-value y)+2^x.length := by omega
    have small : value n+value x-value y<2^x.length := by omega
    rw [ite_eq_left yes,ite_eq_right order,fixedAdd_value false _ n (by simp [wn]),BitXHeap.sub_length,
      Bool.toNat_false,add_zero,shifted,Nat.add_mod_right,Nat.mod_eq_of_lt small]

theorem result_num {w N a b : ℕ} (fit : N<2^w) (ha : a<N) (hb : b<N) :
    result (low a w) (low b w) (low N w) = low (diff N a b) w := by
  have hx : value (low a w)=a := by rw [Update.low_eq,BitXHeap.value_encode (ha.trans fit)]
  have hy : value (low b w)=b := by rw [Update.low_eq,BitXHeap.value_encode (hb.trans fit)]
  have hn : value (low N w)=N := by rw [Update.low_eq,BitXHeap.value_encode fit]
  have h := result_value (low a w) (low b w) (low N w) (by simp [low]) (by simp [low])
    (by rwa [hy,hn])
  rw [hx,hy,hn] at h
  have width := result_length (low a w) (low b w) (low N w) (by simp [low])
  rw [show (low a w).length=w by simp [low]] at width
  calc
    result (low a w) (low b w) (low N w) =
      encode (result (low a w) (low b w) (low N w)).length
        (value (result (low a w) (low b w) (low N w))) := (BitXHeap.encode_value _).symm
    _ = low (diff N a b) w := by rw [width,h,Update.low_eq]

theorem val_sub {N : ℕ} [NeZero N] (a b : ZMod N) : diff N a.val b.val = (a-b).val := by
  have dl := diff_lt (ZMod.val_lt a) (ZMod.val_lt b)
  have c : ((diff N a.val b.val : ℕ):ZMod N) = a-b := by
    apply eq_sub_iff_add_eq.mpr
    calc
      ((diff N a.val b.val : ℕ):ZMod N)+b = ((diff N a.val b.val+b.val:ℕ):ZMod N) := by
        rw [Nat.cast_add,ZMod.natCast_zmod_val]
      _ = a := by
        unfold diff
        split
        · rw [show a.val-b.val+b.val=a.val by omega,ZMod.natCast_zmod_val]
        · rw [show N+a.val-b.val+b.val=N+a.val by have h := ZMod.val_lt b; omega,
            Nat.cast_add,ZMod.natCast_self,zero_add,ZMod.natCast_zmod_val]
  rw [←c,ZMod.val_natCast_of_lt dl]

end BitTape.Mod.Sub
