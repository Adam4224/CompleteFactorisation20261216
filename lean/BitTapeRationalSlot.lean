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


namespace Slot
inductive I where
  | query | table | out | temp | prev | buf
  deriving DecidableEq
instance : Fintype I := ⟨{.query,.table,.out,.temp,.prev,.buf},by intro i;cases i <;> simp⟩

def bank {X : Type} (q y h t r b : X) : I → X
  | .query => q
  | .table => y
  | .out => h
  | .temp => t
  | .prev => r
  | .buf => b

inductive Q where
  | scan (matchKey : Bool) | rewind (hit : Bool) | skip | collect | send | restore | done
  deriving Fintype, DecidableEq

def rule : Rule I Cell Q
  | .scan same,h =>
    match h .query,h .table with
    | some a,some b => (.scan (same && decide (a=b)),bank .pop .pop .stay (.push a) (.push b) .stay)
    | _,_ => (.rewind same,fun _=>.stay)
  | .rewind hit,h =>
    match h .temp with
    | some c => (.rewind hit,bank (if hit then .stay else .push c) .stay .stay .pop .stay .stay)
    | none => (if hit then .collect else .skip,fun _=>.stay)
  | .skip,h =>
    let c := (h .table).getD .last
    (if c=.last then .scan true else .skip,bank .stay .pop .stay .stay (.push c) .stay)
  | .collect,h =>
    let c := (h .table).getD .last
    if c=.last then (.send,fun _=>.stay)
    else (.collect,bank .stay .pop .stay .stay (.push c) (.push c))
  | .send,h =>
    match h .buf with
    | some c => (.send,bank .stay .stay (.push c) .stay .stay .pop)
    | none => (.restore,fun _=>.stay)
  | .restore,h =>
    match h .prev with
    | some c => (.restore,bank .stay (.push c) .stay .stay .pop .stay)
    | none => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem scan (x y : L) (len : x.length=y.length) (s t r : L) (same : Bool) :
    Runs rule (.scan same) (bank x (y++s) [] t r []) (.rewind (same && decide (x=y)))
      (bank [] s [] (push x t) (push y r) []) (x.length+1) := by
  induction x generalizing y t r same with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero len.symm
    cases same <;> exact .one rfl (by intro i;cases i <;> rfl)
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      have eq : (same && decide (a::x=b::y)) = (same && decide (a=b) && decide (x=y)) := by
        simp [Bool.and_assoc]
      rw [eq]
      simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
        (ih y (Nat.succ.inj len) (a::t) (b::r) _)).mono (by omega)

theorem rewind (x s t r : L) (hit : Bool) :
    Runs rule (.rewind hit) (bank x s [] t r []) (if hit then .collect else .skip)
      (bank (if hit then x else push t x) s [] [] r []) (t.length+1) := by
  induction t generalizing x with
  | nil => cases hit <;> exact .one rfl (by intro i;cases i <;> rfl)
  | cons b t ih =>
    cases hit
    · simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        Bool.false_eq_true,ite_false] at ih ⊢
      exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (b::x))).mono (by omega)
    · simp only [List.length_cons,ite_true] at ih ⊢
      exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih x)).mono (by omega)

theorem skip (h : L) (ok : Cell.last ∉ h) (x s r : L) :
    Runs rule .skip (bank x (h++ .last::s) [] [] r []) (.scan true)
      (bank x s [] [] (.last::push h r) []) (h.length+1) := by
  induction h generalizing r with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    have ne : c≠.last := by intro e;subst c; exact ok List.mem_cons_self
    have b : Runs rule .skip (bank x ((c::t)++ .last::s) [] [] r [])
        .skip (bank x (t++ .last::s) [] [] (c::r) []) 1 :=
      .one (by simp [rule,peek,bank,ne]) (by intro i;cases i <;> rfl)
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (b.trans (ih (fun m=>ok (List.mem_cons_of_mem _ m)) (c::r))).mono (by omega)

theorem collect (h : L) (ok : Cell.last ∉ h) (s r b : L) :
    Runs rule .collect (bank [] (h++ .last::s) [] [] r b) .send
      (bank [] (.last::s) [] [] (push h r) (push h b)) (h.length+1) := by
  induction h generalizing r b with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    have ne : c≠.last := by intro e;subst c; exact ok List.mem_cons_self
    have g : Runs rule .collect (bank [] ((c::t)++ .last::s) [] [] r b)
        .collect (bank [] (t++ .last::s) [] [] (c::r) (c::b)) 1 :=
      .one (by simp [rule,peek,bank,ne]) (by intro i;cases i <;> simp [rule,peek,bank,ne,Cmd.act])
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (g.trans (ih (fun m=>ok (List.mem_cons_of_mem _ m)) (c::r) (c::b))).mono (by omega)

theorem send (y h r b : L) :
    Runs rule .send (bank [] y h [] r b) .restore
      (bank [] y (push b h) [] r []) (b.length+1) := by
  induction b generalizing h with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c b ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::h))).mono (by omega)

theorem restore (y h r : L) :
    Runs rule .restore (bank [] y h [] r []) .done
      (bank [] (push r y) h [] [] []) (r.length+1) := by
  induction r generalizing y with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c r ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::y))).mono (by omega)

theorem compare (x y : L) (len : x.length=y.length) (s r : L) :
    Runs rule (.scan true) (bank x (y++s) [] [] r []) (if x=y then .collect else .skip)
      (bank (if x=y then [] else x) s [] [] (push y r) []) (2*x.length+2) := by
  have h := (scan x y len s [] r true).trans (rewind _ _ _ _ _)
  simp only [push,List.append_nil,List.reverse_reverse,List.length_reverse,
    Bool.true_and,decide_eq_true_eq] at h ⊢
  exact h.mono (by omega)

end Slot
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Slot.compare
