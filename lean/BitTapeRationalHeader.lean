module

public import BitTapeRationalArchive
public import BitTapeRationalDenIndex

@[expose] public section

/-! Reuse the prime emitter starting at its key phase, with the
negative marker switched off. Here the final delimiter belongs to
a table entry. The sign template drops that delimiter before use. -/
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

namespace Header

open Emit (I)
def rule : Rule I Cell Bool
  | false,h =>
    match h .residue with
    | some c => (false,Emit.bank .stay .pop .stay (.push c) .stay)
    | none => (true,Emit.bank .stay .stay .stay (.push (.bit false)) .stay)
  | true,_ => (true,fun _=>.stay)

theorem stopped : Stopped rule true := fun _=>rfl

theorem rotate (k r t o : L) :
    Runs rule false (Emit.bank k r [] t o) true
      (Emit.bank k [] [] (.bit false :: push r t) o) (r.length+1) := by
  induction r generalizing t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c r ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::t))).mono (by omega)

def code := chain rule true Emit.rule .key
theorem code_stopped : Stopped code (.inr .done) := chain_stopped _ _ _ Emit.stopped

def price (B n : ℕ) := B+B+3*n+8

theorem run (F : Family N k) (B : ℕ) (a : RationalKey) (pos : negative a=false) (o : L) :
    Runs code (.inl false)
      (Emit.bank (num (B+B) (LiteralPublicRational.code a)) (num N.size (F.keyResidue a).val) [] [] o)
      (.inr .done) (Emit.bank [] [] [] [] (.last::push (annotation F.keyResidue B a) o)) (price B N.size) := by
  let k := num (B+B) (LiteralPublicRational.code a)
  let r := num N.size (F.keyResidue a).val
  have h := rotate k r [] o
  have rev : .bit false :: push r [] = bits (extra F.keyResidue a) := by
    simp [r,push,num,bits,extra,pos,high]
  rw [rev] at h
  have g := ((Emit.key k [] (bits (extra F.keyResidue a)) o).trans (Emit.tag _ _ _)).trans (Emit.exp _ _)
  have q := h.follow stopped g
  simp only [annotation,push,List.reverse_append,List.singleton_append,List.reverse_cons,
    List.append_assoc,k,r,List.length_nil,num_length,extra_length] at q ⊢
  exact q.mono (by unfold price;omega)

end Header
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Header.run
