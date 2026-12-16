module

public import BitTapeRationalParse

@[expose] public section

/-! A tag-one Cantor shell has index p² + 1 for p > 1 and
p² + 2 otherwise. Test whether the square has any high bits, then
perform two concurrent ripple increments, enabling the second only
for the two exceptional inputs. -/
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

namespace Index
open BitTape.Zero (bump bump_low)
inductive I where
  | src | back | out
  deriving DecidableEq
instance : Fintype I := ⟨{.src,.back,.out},by intro i;cases i <;> simp⟩

def bank {X : Type} (s t o : X) : I → X
  | .src => s
  | .back => t
  | .out => o

inductive Q where
  | first | scan (small : Bool) | rewind (small : Bool)
  | add (c d : Bool) | send | done
  deriving Fintype, DecidableEq

def rule : Rule I Cell Q
  | .first,h => (.scan true,bank .pop (.push ((h .src).getD .last)) .stay)
  | .scan a,h =>
    match h .src with
    | some (.bit b) => (.scan (a && !b),bank .pop (.push (.bit b)) .stay)
    | _ => (.rewind a,fun _=>.stay)
  | .rewind a,h =>
    match h .back with
    | some b => (.rewind a,bank (.push b) .pop .stay)
    | _ => (.add true a,fun _=>.stay)
  | .add c d,h =>
    match h .src with
    | some (.bit b) => (.add (b&&c) ((b != c)&&d),bank .pop (.push (.bit ((b != c) != d))) .stay)
    | _ => (.send,fun _=>.stay)
  | .send,h =>
    match h .back with
    | some b => (.send,bank .stay .pop (.push b))
    | _ => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)
theorem stopped : Stopped rule .done := fun _=>rfl

theorem scan (x : List Bool) (t : L) (a : Bool) :
    Runs rule (.scan a) (bank (bits x) t []) (.rewind (a && decide (value x=0)))
      (bank [] ((bits x).reverse++t) []) (x.length+1) := by
  induction x generalizing t a with
  | nil => cases a <;> exact .one rfl (by intro i;cases i <;> rfl)
  | cons b x ih =>
    have eq : (a && decide (value (b::x)=0)) = (a && !b && decide (value x=0)) := by
      cases b <;> simp [value]
    rw [eq]
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit b::t) (a && !b))).mono (by omega)

theorem rewind (x t : L) (a : Bool) :
    Runs rule (.rewind a) (bank x t []) (.add true a) (bank (t.reverse++x) [] []) (t.length+1) := by
  induction t generalizing x with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b t ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (b::x))).mono (by omega)

theorem add (x : List Bool) (t : L) (c d : Bool) :
    Runs rule (.add c d) (bank (bits x) t []) .send
      (bank [] ((bits (bump d (bump c x))).reverse++t) []) (x.length+1) := by
  induction x generalizing t c d with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b x ih =>
    simp only [bump,bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
      (ih (.bit ((b != c) != d)::t) (b&&c) ((b != c)&&d))).mono (by omega)

theorem send (t y : L) :
    Runs rule .send (bank [] t y) .done (bank [] [] (t.reverse++y)) (t.length+1) := by
  induction t generalizing y with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b t ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (b::y))).mono (by omega)

theorem detect (fit : m<2^w) (pos : 0<w) :
    Runs rule .first (bank (num w m) [] []) (.add true (decide (m/2=0)))
      (bank (num w m) [] []) (2*w+2) := by
  cases w with
  | zero => omega
  | succ w =>
    let b := decide (m%2=1)
    let x := encode w (m/2)
    have eq : num (w+1) m = .bit b::bits x := by rw [num,low_eq,encode]; rfl
    have h := scan x [.bit b] true
    have hx : value x=m/2 := value_encode (Read.half_fit fit)
    rw [Bool.true_and,hx] at h
    have g := h.trans (rewind [] _ _)
    rw [List.reverse_append,List.reverse_reverse,List.reverse_singleton,List.singleton_append,List.append_nil] at g
    rw [eq]
    apply ((Runs.one rfl (by intro i;cases i <;> rfl)).trans g).mono
    simp [x,bits];omega

theorem plus (p : ℕ) :
    p*p+1+(decide (p*p/2=0)).toNat=code (.prime p) := by
  change _=Nat.pair 1 p
  unfold Nat.pair
  by_cases h : 1<p
  · have ne : p*p/2 ≠ 0 := by
      have : 2*2≤p*p := by gcongr <;> omega
      omega
    simp [h,ne]
  · interval_cases p <;> decide

theorem run (fit : p*p<2^w) (pos : 0<w) :
    Runs rule .first (bank (num w (p*p)) [] []) .done
      (bank [] [] (num w (code (.prime p)))) (4*w+4) := by
  have t := add (low (p*p) w) [] true (decide (p*p/2=0))
  rw [bump_low,Bool.toNat_true,bump_low,plus,List.append_nil] at t
  have h := ((detect fit pos).trans t).trans (send _ [])
  rw [List.reverse_reverse,List.append_nil] at h
  exact h.mono (by simp [bits,low];omega)

end Index
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Index.run
