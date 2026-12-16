module

public import BitTapeDegree
public import SparseSequentialEvaluation

@[expose] public section

/-! Check the first two coefficients while removing the constant term.
The tail is copied onto a separate tape, even for a failed shape test. -/
namespace BitTape.PolyShape
open BitTape.Field (poly word)
open BitTape.Degree (peak tally)
open SparseRecoveryEuclid (trim)
open SparseRecoveryCodec (PolyTape Code isZeroCode)
open SparseSequentialEvaluation (shape)
open Sparse (encode)
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
variable {k : ℕ}

abbrev L := List Cell
def flag (p : PolyTape k) : L := if shape p then [.mark] else []

namespace Cut

inductive Stack where
  | src | dst | flag | first | rest
  deriving DecidableEq

instance : Fintype Stack := ⟨{.src,.dst,.flag,.first,.rest},by intro i;cases i <;> simp⟩

def bank {α : Type} (a b c d e : α) : Stack → α
  | .src => a
  | .dst => b
  | .flag => c
  | .first => d
  | .rest => e

def setup (a b c : L) : Store Stack Cell := bank a b c [] []

inductive PC where
  | first (z : Bool) | second (x z : Bool) | rest | back | head | done
  deriving DecidableEq, Fintype

def idle : Stack → Cmd Cell := fun _ => .stay

def rule : Rule Stack Cell PC
  | .first z,h =>
    match h .src with
    | some (.bit b) => (.first (z && !b),bank .pop .stay .stay (.push (.bit b)) .stay)
    | some .last => (.second z true,bank .pop .stay .stay (.push .last) .stay)
    | _ => (.done,idle)
  | .second x z,h =>
    match h .src with
    | some (.bit b) => (.second x (z && !b),bank .pop .stay .stay .stay (.push (.bit b)))
    | some .last => (.rest,bank .pop .stay (if x && !z then .push .mark else .stay) .stay (.push .last))
    | _ => (.head,idle)
  | .rest,h =>
    match h .src with
    | some c => (.rest,bank .pop .stay .stay .stay (.push c))
    | none => (.back,idle)
  | .back,h =>
    match h .rest with
    | some c => (.back,bank (.push c) (.push c) .stay .stay .pop)
    | none => (.head,idle)
  | .head,h =>
    match h .first with
    | some c => (.head,bank (.push c) .stay .stay .pop .stay)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem first (b : List Bool) (s t : L) (z : Bool) :
    Runs rule (.first z) (bank (maskRow b++s) [] [] t [])
      (.second (z && b.all fun c => !c) true)
      (bank s [] [] ((maskRow b).reverse++t) []) (b.length+1) := by
  induction b generalizing z t with
  | nil =>
    simp only [List.all_nil,Bool.and_true]
    exact .one rfl (by intro i; cases i <;> rfl)
  | cons c b ih =>
    simp only [List.length_cons,ScaleRun.mask_cons,List.cons_append,List.reverse_cons,
      List.append_assoc,List.all_cons,←Bool.and_assoc]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
      (ih (.bit c::t) (z && !c))).mono (by omega)

theorem second (b : List Bool) (s r t : L) (x z : Bool) :
    Runs rule (.second x z) (bank (maskRow b++s) [] [] r t)
      .rest (bank s [] (if x && !(z && b.all fun c => !c) then [.mark] else [])
        r ((maskRow b).reverse++t)) (b.length+1) := by
  induction b generalizing z t with
  | nil =>
    simp only [List.all_nil,Bool.and_true]
    cases x <;> cases z <;> exact .one rfl (by intro i; cases i <;> rfl)
  | cons c b ih =>
    simp only [List.length_cons,ScaleRun.mask_cons,List.cons_append,List.reverse_cons,
      List.append_assoc,List.all_cons,←Bool.and_assoc]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
      (ih (.bit c::t) (z && !c))).mono (by omega)

theorem rest (s f r t : L) :
    Runs rule .rest (bank s [] f r t) .back (bank [] [] f r (s.reverse++t)) (s.length+1) := by
  induction s generalizing t with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c s ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans (ih (c::t))).mono (by omega)

theorem back (s f r t : L) :
    Runs rule .back (bank s s f r t) .head (bank (t.reverse++s) (t.reverse++s) f r []) (t.length+1) := by
  induction t generalizing s with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans (ih (c::s))).mono (by omega)

theorem head (s a f r : L) :
    Runs rule .head (bank s a f r []) .done (setup (r.reverse++s) a f) (r.length+1) := by
  induction r generalizing s with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c r ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans (ih (c::s))).mono (by omega)

end Cut
end BitTape.PolyShape
#print axioms BitTape.PolyShape.Cut.second
