module

public import BitTapeRationalIndex

@[expose] public section

/-! For denominator identifiers the quadratic shell starts at j = 3.
Handle j = 0, 1, 2 by testing the high digits of the square. In all
cases leave its low bit unchanged and ripple-add up to three on the
tail. -/
namespace BitTape.Rational.Build
open BitTape.Reduce (L)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
open NativeMixedLedger (FieldSlot slotID Family Archive)
open Pick.Content (Code item together seq many nat coords factors atoms line bundle summary coordinates)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
variable {N w k B j m p : ℕ}

namespace DenIndex
open BitTape.Zero (bump bump_low)
open Index (I bank)

inductive Q where
  | first | second | third (a : Bool) | scan (a b : Bool) | rewind (a b : Bool)
  | low (a b : Bool) | add (c d e : Bool) | send | done
  deriving Fintype, DecidableEq

def rule : Rule I Cell Q
  | .first,h => (.second,bank .pop (.push ((h .src).getD .last)) .stay)
  | .second,h => (.third (h .src == some (.bit false)),bank .pop (.push ((h .src).getD .last)) .stay)
  | .third a,h => (.scan (a && (h .src == some (.bit false))) true,bank .pop (.push ((h .src).getD .last)) .stay)
  | .scan a b,h =>
    match h .src with
    | some (.bit c) => (.scan (a && !c) (b && !c),bank .pop (.push (.bit c)) .stay)
    | _ => (.rewind a b,fun _=>.stay)
  | .rewind a b,h =>
    match h .back with
    | some c => (.rewind a b,bank (.push c) .pop .stay)
    | _ => (.low a b,fun _=>.stay)
  | .low a b,h => (.add true a b,bank .pop (.push ((h .src).getD .last)) .stay)
  | .add c d e,h =>
    match h .src with
    | some (.bit b) =>
      let f := b != c
      let g := f != d
      (.add (b&&c) (f&&d) (g&&e),bank .pop (.push (.bit (g != e))) .stay)
    | _ => (.send,fun _=>.stay)
  | .send,h =>
    match h .back with
    | some b => (.send,bank .stay .pop (.push b))
    | _ => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)
theorem stopped : Stopped rule .done := fun _=>rfl

theorem scan (x : List Bool) (t : L) (a b : Bool) :
    Runs rule (.scan a b) (bank (bits x) t [])
      (.rewind (a && decide (value x=0)) (b && decide (value x=0)))
      (bank [] ((bits x).reverse++t) []) (x.length+1) := by
  induction x generalizing t a b with
  | nil => cases a <;> cases b <;> exact .one rfl (by intro i;cases i <;> rfl)
  | cons c x ih =>
    have eq (s : Bool) : (s && decide (value (c::x)=0)) = (s && !c && decide (value x=0)) := by
      cases c <;> simp [value]
    rw [eq,eq b]
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
      (ih (.bit c::t) (a && !c) (b && !c))).mono (by omega)

theorem rewind (x t : L) (a b : Bool) :
    Runs rule (.rewind a b) (bank x t []) (.low a b) (bank (t.reverse++x) [] []) (t.length+1) := by
  induction t generalizing x with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::x))).mono (by omega)

theorem add (x : List Bool) (t : L) (c d e : Bool) :
    Runs rule (.add c d e) (bank (bits x) t []) .send
      (bank [] ((bits (bump e (bump d (bump c x)))).reverse++t) []) (x.length+1) := by
  induction x generalizing t c d e with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b x ih =>
    simp only [bump,bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
      (ih (.bit (((b != c) != d) != e)::t) (b&&c) ((b != c)&&d) (((b != c) != d)&&e))).mono (by omega)

theorem send (t y : L) :
    Runs rule .send (bank [] t y) .done (bank [] [] (t.reverse++y)) (t.length+1) := by
  induction t generalizing y with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b t ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (b::y))).mono (by omega)


theorem detect (i j k : Bool) (x : List Bool) :
    let z := i::j::k::x
    Runs rule .first (bank (bits z) [] [])
      (.low (decide (value z / 2 = 0)) (decide (value z / 8 = 0)))
      (bank (bits z) [] []) (2*z.length+2) := by
  intro z
  have one : Runs rule .first (bank (bits z) [] []) .second
      (bank (bits (j::k::x)) [.bit i] []) 1 := .one rfl (by intro p;cases p <;> rfl)
  have two : Runs rule .second (bank (bits (j::k::x)) [.bit i] []) (.third (!j))
      (bank (bits (k::x)) [.bit j,.bit i] []) 1 :=
    .one (by cases j <;> rfl) (by intro p;cases p <;> rfl)
  have three : Runs rule (.third (!j)) (bank (bits (k::x)) [.bit j,.bit i] []) (.scan (!j && !k) true)
      (bank (bits x) [.bit k,.bit j,.bit i] []) 1 :=
    .one (by cases k <;> rfl) (by intro p;cases p <;> rfl)
  have h := ((((one.trans two).trans three).trans (scan _ _ _ _)).trans (rewind [] _ _ _))
  have eq : (decide (value z / 2 = 0))=(!j && !k && decide (value x=0)) := by
    cases i <;> cases j <;> cases k <;> simp [z,value]
  have eq' : (decide (value z / 8 = 0))=decide (value x=0) := by
    apply decide_eq_decide.mpr
    cases i <;> cases j <;> cases k <;> simp only [z,value,Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [eq,eq']
  simp only [Bool.true_and,List.reverse_append,List.reverse_reverse,List.append_nil] at h
  exact h.mono (by simp [z,bits];omega)

theorem start (fit : m<2^w) (pos : 3≤w) :
    Runs rule .first (bank (num w m) [] [])
      (.low (decide (m/2=0)) (decide (m/8=0))) (bank (num w m) [] []) (2*w+2) := by
  let y := encode w m
  have len : y.length=w := BitXHeap.encode_length _ _
  have v : value y=m := value_encode fit
  rw [num,low_eq]
  change Runs rule .first (bank (bits y) [] []) _ (bank (bits y) [] []) _
  rw [←v,←len]
  match y with
  | i::j::k::x => exact detect i j k x
  | [] | [_] | [_,_] => simp at len;omega

theorem plus (j : ℕ) :
    j*j+2*(1+(decide (j*j/2=0)).toNat+(decide (j*j/8=0)).toNat)=code (.denominator j) := by
  change _=Nat.pair 2 j
  unfold Nat.pair
  by_cases h : 2<j
  · have b : 3*3≤j*j := by gcongr <;> omega
    simp [h,show j*j/2≠0 by omega,show j*j/8≠0 by omega]
  · interval_cases j <;> decide

theorem finish (w m : ℕ) (a b : Bool) :
    Runs rule (.low a b) (bank (num (w+1) m) [] []) .done
      (bank [] [] (num (w+1) (m+2*(1+a.toNat+b.toNat)))) (2*(w+1)+2) := by
  let i := decide (m%2=1)
  have eq : num (w+1) m = .bit i::num w (m/2) := by
    rw [num,low_eq,encode,num,low_eq];rfl
  have fst : Runs rule (.low a b) (bank (num (w+1) m) [] []) (.add true a b)
      (bank (num w (m/2)) [.bit i] []) 1 := by
    rw [eq]
    exact .one rfl (by intro j;cases j <;> rfl)
  have h := add (low (m/2) w) [.bit i] true a b
  rw [bump_low,bump_low,bump_low,Bool.toNat_true] at h
  have q := (fst.trans h).trans (send _ [])
  rw [List.reverse_append,List.reverse_reverse,List.reverse_singleton,List.singleton_append,List.append_nil] at q
  have eq' : num (w+1) (m+2*(1+a.toNat+b.toNat)) =
      .bit i::bits (low (m/2+1+a.toNat+b.toNat) w) := by
    rw [num,low_eq,encode,low_eq,show (m+2*(1+a.toNat+b.toNat))%2=m%2 by omega,
      show (m+2*(1+a.toNat+b.toNat))/2=m/2+1+a.toNat+b.toNat by omega]
    rfl
  rw [eq']
  exact q.mono (by simp [bits,low];omega)

theorem run (fit : j*j<2^w) (pos : 3≤w) :
    Runs rule .first (bank (num w (j*j)) [] []) .done
      (bank [] [] (num w (code (.denominator j)))) (4*w+4) := by
  cases w with
  | zero => omega
  | succ w =>
    have h := (start fit pos).trans (finish _ _ _ _)
    rw [plus] at h
    exact h.mono (by omega)

end DenIndex
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.DenIndex.detect
