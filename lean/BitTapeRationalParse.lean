module

public import BitTapeRationalEach
public import BitTapeZeroBits

@[expose] public section

/-! Read one self-delimited natural into a padded low-first word.
The all-zero width template is returned intact. -/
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


def zeros (w : ℕ) : L := List.replicate w (.bit false)
@[simp] theorem zeros_length (w : ℕ) : (zeros w).length=w := by simp [zeros]
theorem zeros_cons (w : ℕ) : zeros (w+1)=.bit false :: zeros w := List.replicate_succ
theorem num_zero (w : ℕ) : num w 0 = zeros w := by simp [num,Zero.low_zero,bits,zeros]
theorem extend (k : ℕ) (fit : p<2^w) : num w p ++ zeros k=num (w+k) p := by
  induction w generalizing p with
  | zero =>
    have hp : p=0 := by simpa using fit
    subst p
    simp only [Nat.zero_add,num_zero]
    rfl
  | succ w ih =>
    rw [pow_succ] at fit
    have h := ih (p:=p/2) (by omega)
    rw [Nat.succ_add]
    simp only [num,low_eq,encode,bits,List.map_cons,List.cons_append] at h ⊢
    exact congrArg _ h

namespace Parse
inductive I where
  | src | width | tmp | out
  deriving DecidableEq
instance : Fintype I := ⟨{.src,.width,.tmp,.out},by intro i;cases i <;> simp⟩

def bank {X : Type} (s w t o : X) : I → X
  | .src => s
  | .width => w
  | .tmp => t
  | .out => o

inductive Q where
  | read | put | pad | send | done
  deriving DecidableEq
instance : Fintype Q := ⟨{.read,.put,.pad,.send,.done},by intro i;cases i <;> simp⟩

def rule : Rule I Cell Q
  | .read,h => (if h .src=some (.bit true) then .put else .pad,bank .pop .stay .stay .stay)
  | .put,h => (.read,bank .pop .pop (.push ((h .src).getD .last)) .stay)
  | .pad,h =>
    match h .width with
    | some c => (.pad,bank .stay .pop (.push c) .stay)
    | none => (.send,fun _=>.stay)
  | .send,h =>
    match h .tmp with
    | some c => (.send,bank .stay (.push (.bit false)) .pop (.push c))
    | none => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)
theorem stopped : Stopped rule .done := fun _=>rfl

theorem read (x : List Bool) (w : ℕ) (s t : L) :
    Runs rule .read (bank (bits (label x)++s) (zeros (x.length+w)) t []) .pad
      (bank s (zeros w) ((bits x).reverse++t) []) (2*x.length+1) := by
  induction x generalizing t with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact .one rfl (by intro i;cases i <;> rfl)
  | cons b x ih =>
    rw [List.length_cons,Nat.succ_add,zeros_cons]
    have a : Runs rule .read (bank (bits (label (b::x))++s) (.bit false::zeros (x.length+w)) t [])
        .put (bank (.bit b::(bits (label x)++s)) (.bit false::zeros (x.length+w)) t []) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have h := a.trans ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit b::t)))
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at h ⊢
    exact h.mono (by omega)

theorem pad (s y t : L) :
    Runs rule .pad (bank s y t []) .send (bank s [] (y.reverse++t) []) (y.length+1) := by
  induction y generalizing t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c y ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::t))).mono (by omega)

theorem send (s t o y : L) :
    Runs rule .send (bank s y t o) .done
      (bank s (zeros t.length++y) [] (t.reverse++o)) (t.length+1) := by
  induction t generalizing y o with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [zeros,List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::o) (.bit false::y))).mono (by omega)

theorem run (s : L) (fit : p.size≤B) :
    Runs rule .read (bank (stream nat p++s) (zeros B) [] []) .done
      (bank s (zeros B) [] (num B p)) (3*B+3) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le fit
  have h := read (low p p.size) k s []
  have l : (low p p.size).length=p.size := by simp [low]
  rw [l,List.append_nil] at h
  have r := h.trans (pad _ _ _)
  rw [←List.reverse_append,show bits (low p p.size)=num p.size p by rfl,extend k (Nat.lt_size_self p)] at r
  have g := r.trans (send _ _ [] [])
  rw [List.length_reverse,num_length,List.append_nil,List.reverse_reverse,List.append_nil,zeros_length] at g
  rw [nat_eq]
  exact g.mono (by omega)

end Parse
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Parse.run
