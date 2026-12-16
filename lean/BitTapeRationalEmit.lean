module

public import BitTapeRationalLabels

@[expose] public section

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


namespace Emit
inductive I where
  | key | residue | exp | back | dst
  deriving DecidableEq
instance : Fintype I := ⟨{.key,.residue,.exp,.back,.dst},by intro i;cases i <;> simp⟩

def bank {X : Type} (k r e t o : X) : I → X
  | .key => k
  | .residue => r
  | .exp => e
  | .back => t
  | .dst => o

inductive Q where
  | rotate | key | separator | tag | body | exp | done
  deriving DecidableEq
instance : Fintype Q := ⟨{.rotate,.key,.separator,.tag,.body,.exp,.done},by intro i;cases i <;> simp⟩

def rule : Rule I Cell Q
  | .rotate,h =>
    match h .residue with
    | some c => (.rotate,bank .stay .pop .stay (.push c) .stay)
    | none => (.key,bank .stay .stay .stay (.push (.bit true)) .stay)
  | .key,h =>
    match h .key with
    | some c => (.key,bank .pop .stay .stay .stay (.push c))
    | none => (.separator,bank .stay .stay .stay .stay (.push .mark))
  | .separator,_ => (.tag,bank .stay .stay .stay .stay (.push .sep))
  | .tag,h =>
    match h .back with
    | some _ => (.body,bank .stay .stay .stay .stay (.push (.bit true)))
    | none => (.exp,bank .stay .stay .stay .stay (.push (.bit false)))
  | .body,h => (.tag,bank .stay .stay .stay .pop (.push ((h .back).getD .last)))
  | .exp,h =>
    match h .exp with
    | some c => (.exp,bank .stay .stay .pop .stay (.push c))
    | none => (.done,bank .stay .stay .stay .stay (.push .last))
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem rotate (k r e t o : L) :
    Runs rule .rotate (bank k r e t o) .key
      (bank k [] e (.bit true :: push r t) o) (r.length+1) := by
  induction r generalizing t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c r ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::t))).mono (by omega)

theorem key (k e t o : L) :
    Runs rule .key (bank k [] e t o) .tag
      (bank [] [] e t (.sep::.mark::push k o)) (k.length+2) := by
  induction k generalizing o with
  | nil =>
    have x : Runs rule .key (bank [] [] e t o) .separator (bank [] [] e t (.mark::o)) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact x.trans (.one rfl (by intro i;cases i <;> rfl))
  | cons c k ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::o))).mono (by omega)

theorem tag (x : List Bool) (e o : L) :
    Runs rule .tag (bank [] [] e (bits x) o) .exp
      (bank [] [] e [] (push (bits (label x)) o)) (2*x.length+1) := by
  induction x generalizing o with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b x ih =>
    have a : Runs rule .tag (bank [] [] e (bits (b::x)) o) .body
        (bank [] [] e (bits (b::x)) (.bit true::o)) 1 := .one rfl (by intro i;cases i <;> rfl)
    have h := a.trans ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit b::.bit true::o)))
    simp only [push,label,bits,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons] at h ⊢
    exact h.mono (by omega)

theorem exp (e o : L) :
    Runs rule .exp (bank [] [] e [] o) .done
      (bank [] [] [] [] (.last::push e o)) (e.length+1) := by
  induction e generalizing o with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c e ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::o))).mono (by omega)

def price (B n : ℕ) := 4*B+3*n+7
def term (m p e : ℕ) : Entry := (.prime p,(m:ℤ) * -(e:ℤ))

theorem run (F : Family N k) (B m p e : ℕ) (o : L) :
    Runs rule .rotate
      (bank (num (B+B) (code (.prime p))) (num N.size (p%N)) (num (B+B) (m*e)) [] o)
      .done (bank [] [] [] [] (push (packet F.keyResidue B (term m p e)) o)) (price B N.size) := by
  let keyP := num (B+B) (code (.prime p))
  let exponent := num (B+B) (m*e)
  have q := (rotate keyP (num N.size (p%N)) exponent [] o).trans (key _ _ _ _)
  have rev : .bit true :: push (num N.size (p%N)) [] = bits (extra F.keyResidue (.prime p)) := by
    simp [push,num,bits,extra,negative,high,NativeMixedLedger.Family.keyResidue,ZMod.val_natCast]
  rw [rev] at q
  have g := (q.trans (tag _ _ _)).trans (exp _ _)
  simp only [packet,annotation,term,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast,push,
    List.reverse_append,List.singleton_append,List.reverse_cons,
    List.append_assoc,keyP,exponent,num_length,extra_length] at g ⊢
  exact g.mono (by unfold price;omega)

end Emit
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Emit.run
