module

public import BitTapeModRemBlock

@[expose] public section

/-! A long division records the complement of the final borrow on
each high-to-low remainder round. The output is therefore low-first. -/
namespace BitTape.Mod.Div
open BitXHeap (encode value sub rem reduce)

def qbit (d r : List Bool) (b : Bool) : Bool := !(sub (b :: r) d false).2

def quotient (d : List Bool) : List Bool → List Bool
  | [] => []
  | b :: x => qbit d (rem d x) b :: quotient d x

@[simp] theorem quotient_length (d x : List Bool) : (quotient d x).length=x.length := by
  induction x <;> simp [quotient, *]

theorem qbit_eq (d r : List Bool) (b : Bool) (width : r.length=d.length) (hr : value r<value d) :
    (qbit d r b).toNat = value (b :: r) / value d := by
  have len : d.length≤(b :: r).length := by simp [width]
  have twice : value (b :: r)<2*value d := by cases b <;> simp only [value,Bool.toNat_true,Bool.toNat_false] <;> omega
  have pos : 0<value d := Nat.zero_lt_of_lt hr
  by_cases lt : value (b :: r) < value d
  · rw [qbit,(BitXHeap.sub_borrow (b :: r) d len).mpr lt,Nat.div_eq_of_lt lt]
    rfl
  · have ge := Nat.le_of_not_gt lt
    have no : (sub (b :: r) d false).2 = false :=
      Bool.eq_false_iff.mpr (mt (BitXHeap.sub_borrow (b :: r) d len).mp lt)
    have eq : value (b :: r) = (value (b :: r)-value d)+value d*1 := by omega
    rw [qbit,no,eq,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega)]
    rfl

theorem quotient_value (d x : List Bool) (pos : 0<value d) :
    value (quotient d x)=value x/value d := by
  induction x with
  | nil => simp [quotient,value]
  | cons b x ih =>
    have r := BitXHeap.rem_eq d x pos
    have lt : value (rem d x)<value d := by rw [r.2]; exact Nat.mod_lt _ pos
    have p : value (b :: x) = value (b :: rem d x) + value d*(2*(value x/value d)) := by
      simp only [value,r.2]
      conv_lhs => rw [←Nat.mod_add_div (value x) (value d)]
      ring
    change 2*value (quotient d x)+(qbit d (rem d x) b).toNat = value (b :: x)/value d
    rw [ih,qbit_eq d _ _ r.1 lt,p,Nat.add_mul_div_left _ _ pos]
    omega

theorem quotient_encode {u w a d : ℕ} (pos : 0<d) (ha : a<2^u) (hd : d<2^w) :
    quotient (low d w) (low a u) = low (a/d) u := by
  have e : value (low d w)=d := by rw [Update.low_eq,BitXHeap.value_encode hd]
  have f : value (low a u)=a := by rw [Update.low_eq,BitXHeap.value_encode ha]
  calc
    quotient (low d w) (low a u) = encode (quotient (low d w) (low a u)).length
        (value (quotient (low d w) (low a u))) := (BitXHeap.encode_value _).symm
    _ = low (a/d) u := by
      rw [quotient_length,show (low a u).length=u by simp [low],quotient_value _ _ (by rw [e]; exact pos),e,f,Update.low_eq]

end BitTape.Mod.Div
