module

public import BitTapeRationalPrime

@[expose] public section

/-! Serialize a correction key, its framed residue and its absolute
exponent in radix-input order. New cells go onto the reverse stack.
No step traverses previously emitted entries. -/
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


def annotation (r : RationalKey → ZMod N) (B : ℕ) (k : RationalKey) : L :=
  num (B+B) (code k) ++ .mark :: .sep :: bits (label (extra r k))

theorem annotation_length (r : RationalKey → ZMod N) (B : ℕ) (k : RationalKey) :
    (annotation r B k).length = B+B+2*N.size+5 := by
  simp only [annotation,List.length_append,num_length,List.length_cons,bits,List.length_map,
    label_size,extra_length]
  omega

theorem annotation_no_last (r : RationalKey → ZMod N) (B : ℕ) (k : RationalKey) :
    Cell.last ∉ annotation r B k := by simp [annotation,num,bits]

def packet (r : RationalKey → ZMod N) (B : ℕ) (a : Entry) : L :=
  annotation r B a.1 ++ num (B+B) a.2.natAbs ++ [.last]

def tape (r : RationalKey → ZMod N) (B : ℕ) (xs : List Entry) := xs.flatMap (packet r B)

theorem tape_eq (r : RationalKey → ZMod N) (B : ℕ) (xs : List Entry) :
    tape r B xs = source r (B+B) (B+B) xs := by
  simp only [tape,source,input,block,rows,List.flatMap_map]
  apply List.flatMap_congr
  intro a _
  simp [packet,stage,pack,word,data,annotation,high,num,low,bits,digits,←low_eq]

def push (x t : L) := x.reverse++t

theorem push_append (x y t : L) : push (x++y) t=push y (push x t) := by
  simp only [push,List.reverse_append,List.append_assoc]

namespace Labels

inductive I where
  | head | mult | temp | dst
  deriving DecidableEq
instance : Fintype I := ⟨{.head,.mult,.temp,.dst},by intro i;cases i <;> simp⟩

def bank {X : Type} (h m t o : X) : I → X
  | .head => h
  | .mult => m
  | .temp => t
  | .dst => o

inductive Q where
  | header | back | digits | pad | done
  deriving DecidableEq
instance : Fintype Q := ⟨{.header,.back,.digits,.pad,.done},by intro i;cases i <;> simp⟩

def rule : Rule I Cell Q
  | .header,h =>
    match h .head with
    | some c => (.header,bank .pop .stay (.push c) (.push c))
    | none => (.back,fun _=>.stay)
  | .back,h =>
    match h .temp with
    | some c => (.back,bank (.push c) .stay .pop .stay)
    | none => (.digits,fun _=>.stay)
  | .digits,h =>
    match h .mult with
    | some c => (.digits,bank .stay .pop (.push c) (.push c))
    | none => (.pad,fun _=>.stay)
  | .pad,h =>
    match h .temp with
    | some c => (.pad,bank .stay (.push c) .pop (.push (.bit false)))
    | none => (.done,bank .stay .stay .stay (.push .last))
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem head (a x t o : L) :
    Runs rule .header (bank a x t o) .back (bank [] x (push a t) (push a o)) (a.length+1) := by
  induction a generalizing t o with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c a ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::t) (c::o))).mono (by omega)

theorem back (a x t o : L) :
    Runs rule .back (bank a x t o) .digits (bank (push t a) x [] o) (t.length+1) := by
  induction t generalizing a with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::a))).mono (by omega)

theorem digits (a x t o : L) :
    Runs rule .digits (bank a x t o) .pad (bank a [] (push x t) (push x o)) (x.length+1) := by
  induction x generalizing t o with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c x ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::t) (c::o))).mono (by omega)

theorem pad (a x t o : L) :
    Runs rule .pad (bank a x t o) .done (bank a (push t x) [] (.last::(zeros t.length++o))) (t.length+1) := by
  induction t generalizing x o with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [zeros,List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::x) (.bit false::o))).mono (by omega)

def price (B n : ℕ) := 2*(B+B+2*n+5)+2*B+4

theorem run (r : RationalKey → ZMod N) (k : RationalKey) (fit : m<2^B) (o : L) :
    Runs rule .header (bank (annotation r B k) (num B m) [] o) .done
      (bank (annotation r B k) (num B m) [] (push (packet r B (k,(m:ℤ))) o)) (price B N.size) := by
  have h := (((head (annotation r B k) (num B m) [] o).trans (back _ _ _ _)).trans
    (digits _ _ _ _)).trans (pad _ _ _ _)
  simp only [push,List.append_nil,List.reverse_reverse,List.length_reverse,annotation_length,num_length] at h
  rw [packet,Int.natAbs_natCast,←extend B fit]
  simp only [push,List.reverse_append,List.reverse_singleton,List.singleton_append,List.append_assoc]
  rw [show (zeros B).reverse=zeros B by simp [zeros]]
  exact h.mono (by unfold price;omega)

end Labels
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Labels.run
