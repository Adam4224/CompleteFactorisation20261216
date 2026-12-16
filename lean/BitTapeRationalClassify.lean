module

public import BitTapeRationalRecord
public import BitTapeGcd

@[expose] public section

/-! Scan a residue x and its gcd g side by side. The first low
digit and the remaining digits of g test g = 1. Testing x = 0
separates g = N from nontrivial factors because 0 ≤ x < N. -/
namespace BitTape.Rational
open BitTape.Reduce (L header row row_form output_eq)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code grouped)
open FifthSignedSourceWord (RationalKey)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 11000
variable {N w d : ℕ} {a : Entry} {xs : List Entry}

namespace Classify
inductive I where
  | base | div | fail | back | temp
  deriving DecidableEq
instance : Fintype I := ⟨{.base,.div,.fail,.back,.temp},by intro i;cases i <;> simp⟩

def bank {X : Type} (b g f t u : X) : I → X
  | .base => b
  | .div => g
  | .fail => f
  | .back => t
  | .temp => u

inductive Q where
  | first | scan (zero one : Bool) | rewind (keep : Bool) | done
  deriving Fintype, DecidableEq

def rule : Rule I Cell Q
  | .first,h =>
    match h .base,h .div with
    | some (.bit b),some (.bit g) =>
      (.scan (!b) g,bank .pop .pop .stay (.push (.bit b)) (.push (.bit g)))
    | _,_ => (.done,fun _=>.stay)
  | .scan z o,h =>
    match h .base,h .div with
    | some (.bit b),some (.bit g) =>
      (.scan (z && !b) (o && !g),bank .pop .pop .stay (.push (.bit b)) (.push (.bit g)))
    | _,_ => (.rewind (!(z || o)),bank .stay .stay (if z then .push (.bit true) else .stay) .stay .stay)
  | .rewind keep,h =>
    match h .back,h .temp with
    | some b,some g => (.rewind keep,bank (.push b) (if keep then .push g else .stay) .stay .pop .pop)
    | _,_ => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _=>rfl

def failure (z : Bool) : L := if z then [.bit true] else []

theorem scan (x y : List Bool) (len : x.length=y.length) (z o : Bool) (t u : L) :
    let a := z && decide (value x=0)
    let b := o && decide (value y=0)
    Runs rule (.scan z o) (bank (bits x) (bits y) [] t u) (.rewind (!(a || b)))
      (bank [] [] (failure a) ((bits x).reverse++t) ((bits y).reverse++u)) (x.length+1) := by
  induction x generalizing y z o t u with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero len.symm
    cases z <;> cases o <;> exact .one rfl (by intro i;cases i <;> rfl)
  | cons c x ih =>
    cases y with
    | nil => simp at len
    | cons d y =>
      have eq (s b : Bool) (bs : List Bool) :
          (s && decide (value (b::bs)=0)) = (s && !b && decide (value bs=0)) := by
        cases b <;> simp [value]
      simp only [eq,bits,List.map_cons,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
        (ih y (Nat.succ.inj len) (z && !c) (o && !d) (.bit c::t) (.bit d::u))).mono (by omega)

theorem rewind (keep : Bool) (x y f t u : L) (len : t.length=u.length) :
    Runs rule (.rewind keep) (bank x y f t u) .done
      (bank (t.reverse++x) (if keep then u.reverse++y else y) f [] []) (t.length+1) := by
  induction t generalizing x y u with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero len.symm
    cases keep <;> exact .one rfl (by intro i;cases i <;> rfl)
  | cons a t ih =>
    cases u with
    | nil => simp at len
    | cons b u =>
      cases keep
      · simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
          Bool.false_eq_true,ite_false] at ih ⊢
        exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
          (ih (a::x) y u (Nat.succ.inj len))).mono (by omega)
      · simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
          ite_true] at ih ⊢
        exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
          (ih (a::x) (b::y) u (Nat.succ.inj len))).mono (by omega)

theorem read (a b : Bool) (x y : List Bool) (len : x.length=y.length) :
    let z := decide (value (a::x)=0)
    let o := decide (value (b::y)=1)
    Runs rule .first (bank (bits (a::x)) (bits (b::y)) [] [] []) .done
      (bank (bits (a::x)) (if !(z || o) then bits (b::y) else []) (failure z) [] []) (2*(x.length+1)+2) := by
  have u := scan x y len (!a) b [.bit a] [.bit b]
  have q : (decide (value (a::x)=0)) = (!a && decide (value x=0)) := by cases a <;> simp [value]
  have r : (decide (value (b::y)=1)) = (b && decide (value y=0)) := by
    cases b <;> simp [value]
  dsimp only
  rw [q,r]
  have g := ((Runs.one (q:=Q.first) (P:=rule) (m:=bank (bits (a::x)) (bits (b::y)) [] [] [])
    rfl (by intro i;cases i <;> rfl)).trans u).trans
      (rewind _ _ _ _ _ _ (by simp [bits,len]))
  simp only [List.reverse_append,List.reverse_singleton,List.reverse_reverse,List.singleton_append,
    List.append_nil,bits,List.map_cons,List.length_append,List.length_reverse,List.length_map,
    List.length_singleton] at g ⊢
  exact g.mono (by omega)

def divisor (w x g : ℕ) : L := if x=0 ∨ g=1 then [] else num w g

theorem run {x g : ℕ} (hx : x<2^w) (hg : g<2^w) (pos : 0<w) :
    Runs rule .first (bank (num w x) (num w g) [] [] []) .done
      (bank (num w x) (divisor w x g) (failure (decide (x=0))) [] []) (2*w+2) := by
  cases w with
  | zero => omega
  | succ w =>
    have h := read (decide (x%2=1)) (decide (g%2=1)) (encode w (x/2)) (encode w (g/2)) (by simp)
    change Runs rule .first (bank (bits (encode (w+1) x)) (bits (encode (w+1) g)) [] [] []) .done
      (bank (bits (encode (w+1) x))
        (if !(decide (value (encode (w+1) x)=0) || decide (value (encode (w+1) g)=1))
          then bits (encode (w+1) g) else [])
        (failure (decide (value (encode (w+1) x)=0))) [] []) (2*((encode w (x/2)).length+1)+2) at h
    simpa only [num,low_eq,BitXHeap.encode_length,value_encode hx,value_encode hg,
      divisor,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,←not_or,ite_not] using h

end Classify
end BitTape.Rational
#print axioms BitTape.Rational.Classify.read
