module

public import BitTapeRationalPrepare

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

namespace Prepare

def rowPrice (B n : ℕ) := Mod.Rem.price B n+Rect.price B B+Header.price B n+18*B+25

theorem parse_exec (pos : 0<N) (fit : m.size≤B) (s t c : L) :
    parse.Exec (mem B N (stream nat m++s) t c [] [] [] [])
      (mem B N s t c [] [] [] (num N.size (m%N))) (Mod.Rem.price B N.size+4*B+7) := by
  let a := num B m
  let r := num N.size (m%N)
  have x : get.Exec (mem B N (stream nat m++s) t c [] [] [] []) (mem B N s t c a [] [] []) (3*B+3) :=
    parseLink.invoke Parse.stopped (Parse.run s fit)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have y : rem.Exec (mem B N s t c a [] [] []) (mem B N s t c a [] [] r) (Mod.Rem.price B N.size) :=
    remLink.subrun (Mod.Rem.exec_nat pos (Nat.lt_size_self N) (Nat.size_le.mp fit))
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have z : (Block.clear Port.arg).Exec (mem B N s t c a [] [] r)
      (mem B N s t c [] [] [] r) (a.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  exact ((x.seq y).seq z).mono (by simp only [a,num_length];omega)

theorem pair_exec (N : ℕ) (width : 2≤B) (fit : j<2^B) (s t r : L) :
    pair.Exec (mem B N s t (num B j) [] [] [] r)
      (mem B N s t (num B j) [] [] (num (B+B) (code (.denominator j))) r)
      (Rect.price B B+12*B+13) := by
  let c := num B j
  let q := num (B+B) (j*j)
  let a := num (B+B) (code (.denominator j))
  have x : copy.Exec (mem B N s t c [] [] [] r) (mem B N s t c c [] [] r) (3*c.length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have y : square.Exec (mem B N s t c c [] [] r) (mem B N s t c c q [] r) (Rect.price B B) :=
    squareLink.invoke (Rect.stopped false) (Prime.mul fit fit)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have z : (Block.clear Port.arg).Exec (mem B N s t c c q [] r)
      (mem B N s t c [] q [] r) (c.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have le : j*j<2^(B+B) := by rw [pow_add];exact Nat.mul_self_lt_mul_self fit
  have v : key.Exec (mem B N s t c [] q [] r) (mem B N s t c [] [] a r) (4*(B+B)+4) :=
    denLink.invoke DenIndex.stopped (DenIndex.run le (by omega))
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  exact (((x.seq y).seq z).seq v).mono (by simp only [c,num_length];omega)

theorem row_exec (F : Family N k) (pos : 0<N) (width : 2≤B)
    (fit : j<2^B) (den : (F.denominator j).size≤B) (s t : L) :
    row.Exec (frame B N j (stream nat (F.denominator j)++s) t)
      (frame B N (j+1) s (push (Slot.record F B j) t)) (rowPrice B N.size) := by
  let c := num B j
  let a := num (B+B) (code (.denominator j))
  let x := num N.size (F.denominator j%N)
  let y := push c t
  let d := num B (j+1)
  have h := (parse_exec pos den s t c).seq (pair_exec N width fit s t x)
  have i : inc.Exec (mem B N s t c [] [] a x) (mem B N s y d [] [] a x) (2*B+2) :=
    incLink.invoke Counter.stopped (Counter.run B j t)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have p := Header.run F B (.denominator j) rfl y
  rw [show (F.keyResidue (.denominator j)).val=F.denominator j%N from ZMod.val_natCast _ _] at p
  have e : emit.Exec (mem B N s y d [] [] a x)
      (frame B N (j+1) s (.last::push (annotation F.keyResidue B (.denominator j)) y)) (Header.price B N.size) :=
    emitLink.invoke Header.code_stopped p
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  rw [Slot.record,push_append,push_append]
  exact ((h.seq i).seq e).mono (by unfold rowPrice;omega)

end Prepare
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Prepare.row_exec
