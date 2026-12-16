module

public import BitTapeScaleMathShift

@[expose] public section

/-! One high-to-low binary pass for multiplication by X.
The last input coefficient determines whether the field word is subtracted.
The missing low coefficient of the shifted input is a literal zero. -/
namespace BitTape.ScaleMath
open SparseBitPolynomial SparseBitField SparseSolverField
open SparseRecoveryCodec (Code)
open BitTape.Sparse (encode length_encode)
open Polynomial
variable {k : ℕ}

def bit (a : ZMod 2) := decide (a ≠ 0)

def feedback (r m b : Bool) := Bool.xor b (r && m)

def taps (k : ℕ) (f : Word) : List Bool := (encode (toBlock (k:=k) f)).reverse

@[simp] theorem length_taps (k : ℕ) (f : Word) : (taps k f).length = k := by simp [taps]

def shiftBits (ms x : List Bool) : List Bool :=
  match x.reverse with
  | [] => []
  | r::t => (List.zipWith (feedback r) ms (t ++ [false])).reverse

private theorem feedback_bit (r m b : ZMod 2) : bit (b + r*m) = feedback (bit r) (bit m) (bit b) := by
  revert r m b
  decide

theorem encode_cancel (f a : Word) (k : ℕ) :
    encode (toBlock (k:=k) (cancel f k 0 a)) =
      List.zipWith (feedback (bit (a.getD k 0))) (encode (toBlock (k:=k) f)) (encode (toBlock (k:=k) a)) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  have e : (cancel f k 0 a).getD i 0 = a.getD i 0 + a.getD k 0 * f.getD i 0 := by
    rw [←coeff_value, cancel, value_add,value_shift,value_scale, pow_zero, one_mul, coeff_add,
      coeff_C_mul,coeff_value,coeff_value,Nat.add_zero]
  simp only [List.getElem_zipWith,encode,List.getElem_ofFn,toBlock,e]
  exact feedback_bit _ _ _

theorem encode_take (a : Word) (hk : k ≤ a.length) :
    encode (toBlock (k:=k) a) = (a.map bit).take k := by
  apply List.ext_getElem
  · simp [hk]
  intro i hi hj
  rw [length_encode] at hi
  simp only [List.getElem_take,List.getElem_map,encode,List.getElem_ofFn,toBlock]
  exact congrArg bit (List.getD_eq_getElem a 0 (hi.trans_le hk))

theorem shiftBits_encode (f : Word) (x : Code k) :
    shiftBits (taps k f) (encode x) = encode (timesX f x) := by
  unfold shiftBits
  cases rev : (encode x).reverse with
  | nil =>
    have eq := congrArg List.length rev
    simp only [List.length_reverse,length_encode,List.length_nil] at eq
    subst k
    rfl
  | cons r t =>
    have len : t.length + 1 = k := by simpa using congrArg List.length rev.symm
    have val : encode x = t.reverse ++ [r] := by simpa using congrArg List.reverse rev
    have mapped : (0::ofBlock x).map bit = (false::t.reverse) ++ [r] := by
      have he : (ofBlock x).map bit = encode x := List.map_ofFn
      rw [List.map_cons,he,val]
      rfl
    have top : bit ((0::ofBlock x).getD k 0) = r := by
      rw [←List.getD_map _ _ bit,mapped,List.getD_append_right _ _ _ _ (by simpa using len.le)]
      simp [len.symm]
    have bot : encode (toBlock (k:=k) (0::ofBlock x)) = false::t.reverse := by
      rw [encode_take _ (by simp [ofBlock]),mapped]
      have e : (false::t.reverse).length = k := by simpa using len
      rw [← e, List.take_left]
    rw [timesX,encode_cancel,top,bot]
    change (List.zipWith (feedback r) (taps k f) (t ++ [false])).reverse = _
    rw [List.reverse_zipWith (by simp [len]), taps, List.reverse_reverse]
    simp

def emitColumns (ms : List Bool) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | n+1,x => x :: emitColumns ms n (shiftBits ms x)

theorem emit_eq (f : Word) (a : Code k) (n : ℕ) :
    emitColumns (taps k f) n (encode a) =
      List.ofFn (fun i : Fin n=>encode ((timesX f)^[i.val] a)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [emitColumns,shiftBits_encode,ih,List.ofFn_succ]
    rfl

theorem emit_columns (s : Seed k) (a : Code k) :
    emitColumns (taps k (seedWord s)) k (encode a) = columns (seedWord s) a := by
  rw [emit_eq, List.ofFn_eq_map,columns]
  exact congrArg (fun g=>(List.finRange k).map g) (funext fun j=>congrArg encode (iterated_unit s a j))

end BitTape.ScaleMath
#print axioms BitTape.ScaleMath.emit_columns
