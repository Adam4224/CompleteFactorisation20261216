module

public import BitTapeRationalParse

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

namespace Counter
open BitTape.Zero (bump bump_low)

inductive I where
  | number | back | dst
  deriving DecidableEq
instance : Fintype I := ⟨{.number,.back,.dst},by intro i;cases i <;> simp⟩

def bank {X : Type} (a b c : X) : I → X
  | .number => a
  | .back => b
  | .dst => c

inductive Q where
  | carry (c : Bool) | send | done
  deriving Fintype, DecidableEq

def rule : Rule I Cell Q
  | .carry c,h =>
    match h .number with
    | some (.bit b) => (.carry (b&&c),bank .pop (.push (.bit (b != c))) (.push (.bit b)))
    | _ => (.send,fun _=>.stay)
  | .send,h =>
    match h .back with
    | some c => (.send,bank (.push c) .pop .stay)
    | none => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem carry (x : List Bool) (t o : L) (c : Bool) :
    Runs rule (.carry c) (bank (bits x) t o) .send
      (bank [] ((bits (bump c x)).reverse++t) ((bits x).reverse++o)) (x.length+1) := by
  induction x generalizing t o c with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b x ih =>
    simp only [bump,bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
      (ih (.bit (b != c)::t) (.bit b::o) (b&&c))).mono (by omega)

theorem send (x t o : L) :
    Runs rule .send (bank x t o) .done (bank (t.reverse++x) [] o) (t.length+1) := by
  induction t generalizing x with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b t ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (b::x))).mono (by omega)

theorem run (B j : ℕ) (o : L) :
    Runs rule (.carry true) (bank (num B j) [] o) .done
      (bank (num B (j+1)) [] ((num B j).reverse++o)) (2*B+2) := by
  have h := carry (low j B) [] o true
  rw [bump_low,Bool.toNat_true,List.append_nil] at h
  have g := h.trans (send _ _ _)
  rw [List.reverse_reverse,List.append_nil] at g
  exact g.mono (by simp [bits,low];omega)

end Counter
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Counter.run
