module

public import BitTapeRationalRule

@[expose] public section

namespace BitTape.Rational
open BitTape.Reduce (Stack L bank setup both idle row recBody output_eq row_size no_last header header_size row_form)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 700000

open BitXHeap (encode value value_encode encode_value encode_length)
open BitTape.Rect (sumBits sum_value sum_length)

def label : List Bool → List Bool
  | [] => [false]
  | b::bs => true::b::label bs

@[simp] theorem label_size (v : List Bool) : (label v).length=2*v.length+1 := by
  induction v <;> simp [label, *]; omega

theorem keep (v : List Bool) (x y t s : L) :
    Run .header (bank (bits (label v)++x) (bits (label v)++y) t s) (.add false)
      (bank x y ((bits (label v)).reverse++t) s) (label v).length := by
  induction v generalizing t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b bs ih =>
    have h : Run .header
        (bank (bits (label (b::bs))++x) (bits (label (b::bs))++y) t s)
        .value (bank (.bit b::(bits (label bs)++x)) (.bit b::(bits (label bs)++y))
          (.bit true::t) s) 1 := .one rfl (by intro i;cases i <;> rfl)
    have g := h.trans ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit b::.bit true::t)))
    simp only [bits,label,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons] at g ⊢
    exact g.mono (by omega)

theorem add (carry : Bool) (a b : List Bool) (len : a.length=b.length) (x y t s : L) :
    Run (.add carry) (bank (bits a ++ .last :: x) (bits b ++ .last :: y) t s) .clear
      (bank (.last :: x) y ((bits ((sumBits true carry a b).take a.length)).reverse ++ t) s)
      (a.length+1) := by
  induction a generalizing b t carry with
  | nil =>
    cases b with
    | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
    | cons => simp at len
  | cons c a ih =>
    cases b with
    | nil => simp at len
    | cons d b =>
      have first : Run (.add carry)
          (bank (bits (c::a) ++ .last :: x) (bits (d::b) ++ .last :: y) t s)
          (.add (Rect.addDigit c d carry).2)
          (bank (bits a ++ .last :: x) (bits b ++ .last :: y)
            (.bit (Rect.addDigit c d carry).1 :: t) s) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      simpa only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.length_cons,Nat.one_add,sumBits,Bool.true_and,List.take_succ_cons] using
        first.trans (ih _ b (Nat.succ.inj len) _)

theorem trunc (d n : ℕ) : (encode (d+1) n).take d = encode d n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => rw [encode,List.take_succ_cons,ih]; rfl

theorem digits_sum {a b d : ℕ} (ha : a<2^d) (hb : b<2^d) :
    (sumBits true false (encode d a) (encode d b)).take (encode d a).length=encode d (a+b) := by
  have len : (encode d a).length=(encode d b).length := by simp
  have val : value (sumBits true false (encode d a) (encode d b)) = a+b := by
    simp [sum_value _ _ _ _ len,value_encode ha,value_encode hb]
  have h := encode_value (sumBits true false (encode d a) (encode d b))
  rw [sum_length _ _ _ _ len,val,encode_length] at h
  rw [←h,encode_length,trunc]

def data (v : List Bool) (d m : ℕ) := label v ++ encode d m

theorem same (v : List Bool) {d a b : ℕ} (ha : a<2^d) (hb : b<2^d)
    (x y t s : L) :
    Run .header (bank (bits (data v d b) ++ .last :: x) (bits (data v d a) ++ .last :: y) t s) .fold
      (bank (t.reverse ++ bits (data v d (a+b)) ++ .last :: x) y [] [])
      (2*(data v d a).length+s.length+t.length+3) := by
  have one := keep v (bits (encode d b) ++ .last::x) (bits (encode d a) ++ .last::y) t s
  have two := add false (encode d b) (encode d a) (by simp) x y ((bits (label v)).reverse++t) s
  rw [digits_sum hb ha,Nat.add_comm b a] at two
  have three := (((one.trans two).trans (clear _ _ _ _)).trans (emit _ _ _))
  simp only [data,bits,List.map_append,List.reverse_append,List.reverse_reverse,List.append_assoc,
    List.length_append,List.length_reverse,List.length_map,encode_length] at three ⊢
  exact three.mono (by omega)

end BitTape.Rational
#print axioms BitTape.Rational.same
