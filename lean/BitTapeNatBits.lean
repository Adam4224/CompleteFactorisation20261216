module

public import BitXHeapWord

@[expose] public section

/-! Low-first rectangular multiplication. After reading a digit of the
first operand, the low bit of the partial sum is final. The next
accumulator has exactly the width of the second operand. -/
namespace BitTape.Rect
open BitXHeap (value)

def addDigit (x y carry : Bool) : Bool × Bool :=
  (xor (xor x y) carry,(x && y) || (carry && (x || y)))

theorem addDigit_value (x y carry : Bool) :
    (addDigit x y carry).1.toNat + 2*(addDigit x y carry).2.toNat = x.toNat+y.toNat+carry.toNat := by
  cases x <;> cases y <;> cases carry <;> decide

def sumBits (enable carry : Bool) : List Bool → List Bool → List Bool
  | x :: xs, y :: ys =>
    let d := addDigit x (enable && y) carry
    d.1 :: sumBits enable d.2 xs ys
  | _, _ => [carry]

theorem sum_length (enable carry : Bool) (x y : List Bool) (width : x.length = y.length) :
    (sumBits enable carry x y).length = x.length+1 := by
  induction x generalizing y carry with
  | nil => cases y <;> rfl
  | cons x xs ih =>
    cases y with
    | nil => simp at width
    | cons y ys =>
      have tail : xs.length = ys.length := by simpa using width
      simp only [sumBits,List.length_cons,ih _ ys tail]

theorem sum_value (enable carry : Bool) (x y : List Bool) (width : x.length = y.length) :
    value (sumBits enable carry x y) = value x + (if enable then value y else 0) + carry.toNat := by
  induction x generalizing y carry with
  | nil =>
    have nil := List.length_eq_zero_iff.mp width.symm
    subst y
    simp [sumBits,value]
  | cons x xs ih =>
    cases y with
    | nil => simp at width
    | cons y ys =>
      have tail : xs.length = ys.length := by simpa using width
      have next := ih (addDigit x (enable && y) carry).2 ys tail
      have digit := addDigit_value x (enable && y) carry
      simp only [sumBits,value]
      rw [next]
      cases enable <;> simp at digit ⊢ <;> omega

theorem split_value (xs : List Bool) : value xs = 2*value xs.tail + (xs.headD false).toNat := by
  cases xs <;> rfl

def productFrom : List Bool → List Bool → List Bool → List Bool
  | [], _, acc => acc
  | b :: bs, y, acc =>
    let next := sumBits b false acc y
    next.headD false :: productFrom bs y next.tail

private theorem accumulator_width (b : Bool) (acc y : List Bool) (width : acc.length = y.length) :
    (sumBits b false acc y).tail.length = y.length := by
  rw [List.length_tail,sum_length b false acc y width,width]
  omega

theorem product_length (x y acc : List Bool) (width : acc.length = y.length) :
    (productFrom x y acc).length = x.length+y.length := by
  induction x generalizing acc with
  | nil => simpa [productFrom] using width
  | cons b bs ih =>
    rw [productFrom,List.length_cons,List.length_cons,ih _ (accumulator_width b acc y width)]
    omega

theorem product_value (x y acc : List Bool) (width : acc.length = y.length) :
    value (productFrom x y acc) = value acc + value x*value y := by
  induction x generalizing acc with
  | nil => simp [productFrom,value]
  | cons b bs ih =>
    have s := sum_value b false acc y width
    have pair := split_value (sumBits b false acc y)
    rw [productFrom,value,value,ih _ (accumulator_width b acc y width)]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.toNat_false,Bool.toNat_true,Nat.add_zero] at s ⊢ <;>
      nlinarith only [s,pair]

def mulBits (x y : List Bool) : List Bool := productFrom x y (List.replicate y.length false)

@[simp] theorem mulBits_length (x y : List Bool) : (mulBits x y).length = x.length+y.length :=
  product_length x y _ (List.length_replicate ..)

private theorem value_zeros (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n <;> simp [List.replicate_succ,value, *]

theorem mulBits_value (x y : List Bool) : value (mulBits x y) = value x*value y := by
  rw [mulBits,product_value x y _ (List.length_replicate ..),value_zeros,Nat.zero_add]

theorem mulBits_eq (x y : List Bool) : mulBits x y = BitXHeap.encode (x.length+y.length) (value x*value y) := by
  rw [←mulBits_length,←mulBits_value,BitXHeap.encode_value]

end BitTape.Rect
