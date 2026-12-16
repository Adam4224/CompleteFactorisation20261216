module

public import BitTapePickScalarRead
public import BitTapeModUpdate

@[expose] public section

/-! Write the low-first unit at exactly the width of a retained modulus.
Read one cell before zero-filling the higher positions, then prepend one. -/
namespace BitTape.Pick.InitOne
open Scalar (num)
open Scalar.Read (I triple)
open BitTape.Mod.Update (num_length low_eq)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
abbrev L := List Cell

inductive Q where
  | start | zeros | back | done
  deriving DecidableEq
instance : Fintype Q := ⟨{.start,.zeros,.back,.done},by intro i;cases i <;> simp⟩

def idle : I → Cmd Cell := fun _=>.stay

def rule : Rule I Cell Q
  | .start,h =>
    match h .src with
    | some c => (.zeros,triple .pop (.push c) .stay)
    | none => (.done,idle)
  | .zeros,h =>
    match h .src with
    | some c => (.zeros,triple .pop (.push c) (.push (.bit false)))
    | none => (.back,triple .stay .stay (.push (.bit true)))
  | .back,h =>
    match h .tmp with
    | some c => (.back,triple (.push c) .pop .stay)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem zeros (n t o : L) :
    Runs rule .zeros (triple n t o) .back
      (triple [] (n.reverse ++ t) (.bit true :: (List.replicate n.length (.bit false) ++ o)))
      (n.length+1) := by
  induction n generalizing t o with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c n ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
      (ih (c::t) (.bit false::o))).mono (by omega)

theorem back (n t o : L) :
    Runs rule .back (triple n t o) .done (triple (t.reverse++n) [] o) (t.length+1) := by
  induction t generalizing n with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::n))).mono (by omega)

theorem run (N w : ℕ) (pos : 0<w) :
    Runs rule .start (triple (num w N) [] []) .done (triple (num w N) [] (num w 1)) (2*w+2) := by
  cases w with
  | zero => contradiction
  | succ w =>
    let c := Cell.bit (decide (N%2=1))
    let n := bits (BitXHeap.encode w (N/2))
    have len : n.length=w := by simp [n,bits]
    have eq : num (w+1) N=c::n := by rw [num,low_eq,BitXHeap.encode]; rfl
    have out : num (w+1) 1=.bit true::List.replicate w (.bit false) := by
      rw [num,low_eq,BitXHeap.encode,show 1/2=0 by rfl,Verify.encode_zero]
      simp [bits]
    have h : Runs rule .start (triple (c::n) [] []) .zeros (triple n [c] []) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have g := h.trans (zeros n [c] [])
    rw [len,List.append_nil] at g
    have k := back [] (n.reverse++[c]) (num (w+1) 1)
    rw [List.append_nil,←List.reverse_cons,List.reverse_reverse,List.reverse_cons,out] at k
    rw [eq,out]
    exact (g.trans k).mono (by simp [len];omega)

end BitTape.Pick.InitOne
#print axioms BitTape.Pick.InitOne.run
