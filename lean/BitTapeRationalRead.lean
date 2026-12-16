module

public import BitTapeRationalSort
public import BitTapeModUpdate

@[expose] public section

/-! Read a grouped record. Its label yields the sign and a bare
residue. The first magnitude bit sets an odd flag and all remaining
digits give the halved exponent. A second flag tests the high part. -/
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


namespace Read
inductive I where
  | src | base | exp | neg | odd | active | tmp
  deriving DecidableEq
instance : Fintype I := ⟨{.src,.base,.exp,.neg,.odd,.active,.tmp},by intro i;cases i <;> simp⟩

inductive Q where
  | head | tag | sign | more | val | first | high (seen : Bool) | send | done
  deriving Fintype, DecidableEq

def bank {X : Type} (s b e n o a t : X) : I → X
  | .src => s
  | .base => b
  | .exp => e
  | .neg => n
  | .odd => o
  | .active => a
  | .tmp => t

def rule : Rule I Cell Q
  | .head,h =>
    (if h .src = some .sep then .tag else .head, bank .pop .stay .stay .stay .stay .stay .stay)
  | .tag,_ => (.sign,bank .pop .stay .stay .stay .stay .stay .stay)
  | .sign,h => (.more,bank .pop .stay .stay (.push ((h .src).getD .last)) .stay .stay .stay)
  | .more,h =>
    (if h .src = some (.bit true) then .val else .first,bank .pop .stay .stay .stay .stay .stay .stay)
  | .val,h => (.more,bank .pop (.push ((h .src).getD .last)) .stay .stay .stay .stay .stay)
  | .first,h =>
    match h .src with
    | some (.bit b) => (.high false,bank .pop .stay .stay .stay (.push (.bit b)) .stay .stay)
    | _ => (.done,bank .pop .stay .stay .stay (.push (.bit false)) (.push (.bit false)) .stay)
  | .high seen,h =>
    match h .src with
    | some (.bit b) => (.high (seen || b),bank .pop .stay .stay .stay .stay .stay (.push (.bit b)))
    | _ => (.send,bank .pop .stay .stay .stay .stay (.push (.bit seen)) .stay)
  | .send,h =>
    match h .tmp with
    | some c => (.send,bank .stay .stay (.push c) .stay .stay .stay .pop)
    | none => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _=>rfl

def start (s : L) := bank s [] [] [] [] [] []

theorem discard (z : List Bool) (s : L) :
    Runs rule .head (start (bits z ++ .sep::s)) .tag (start s) (z.length+1) := by
  induction z with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b z ih =>
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans ih).mono (by simp;omega)

theorem readLabel (z : List Bool) (s b n : L) :
    Runs rule .more (bank (bits (label z)++s) b [] n [] [] []) .first
      (bank s ((bits z).reverse++b) [] n [] [] []) (2*z.length+1) := by
  induction z generalizing b with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c z ih =>
    have h : Runs rule .more (bank (bits (label (c::z))++s) b [] n [] [] []) .val
        (bank (.bit c::(bits (label z)++s)) b [] n [] [] []) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have g := h.trans ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit c::b)))
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons] at g ⊢
    exact g.mono (by omega)

theorem take (z : List Bool) (s b n o t : L) (seen : Bool) :
    Runs rule (.high seen) (bank (bits z++ .last::s) b [] n o [] t) .send
      (bank s b [] n o [.bit (seen || decide (0<value z))] ((bits z).reverse++t)) (z.length+1) := by
  induction z generalizing t seen with
  | nil =>
    simp only [value,lt_self_iff_false,decide_false,Bool.or_false]
    exact .one rfl (by intro i;cases i <;> rfl)
  | cons c z ih =>
    have eq : (seen || decide (0<value (c::z))) = (seen || c || decide (0<value z)) := by
      cases c <;> simp [value]
    rw [eq]
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit c::t) (seen || c))).mono (by omega)

theorem send (s b n o a t e : L) :
    Runs rule .send (bank s b e n o a t) .done (bank s b (t.reverse++e) n o a []) (t.length+1) := by
  induction t generalizing e with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::e))).mono (by omega)

end Read
end BitTape.Rational
#print axioms BitTape.Rational.Read.take
