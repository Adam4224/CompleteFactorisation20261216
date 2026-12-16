module

public import BitTapeRationalDenRow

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

def tablePrice (k B n : ℕ) :=
  (k+1)*(rowPrice B n+2)+(k+1)*(B+(B+B+2*n+5)+1)+4*B+11

variable (F : Family N k) (pos : 0<N) (width : 2≤B) (room : k<2^B)
  (den : ∀ i,i≤k → (F.denominator i).size≤B)

include pos width room den in
theorem loop_exec (j l : ℕ) (le : j+l≤k+1) (o : L) :
    let ids := List.range' j l
    (row.loop .src).Exec
      (frame B N j (ids.flatMap fun i=>stream nat (F.denominator i)) o)
      (frame B N (j+l) [] (push (ids.flatMap (Slot.record F B)) o)) (l*(rowPrice B N.size+2)+1) := by
  induction l generalizing j o with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add]
    exact Block.exit row (i:=.src) (m:=frame B N j [] o) rfl
  | succ l ih =>
    let tail := List.range' (j+1) l
    let s := tail.flatMap fun i=>stream nat (F.denominator i)
    have q := row_exec F pos width ((by omega : j≤k).trans_lt room) (den j (by omega)) s o
    have h := ih (j+1) (by omega) (push (Slot.record F B j) o)
    have ne : (frame B N j (stream nat (F.denominator j)++s) o) .src≠[] := by
      change stream nat (F.denominator j)++s ≠ []
      intro empty
      have eq := congrArg List.length empty
      rw [List.length_append,nat_length,List.length_nil] at eq
      omega
    dsimp only
    rw [List.range'_succ,List.flatMap_cons,List.flatMap_cons,push_append,
      show j+l.succ=j+1+l by omega]
    exact (q.iter ne h).mono (by rw [Nat.succ_mul];omega)

include pos width room den in
theorem table_exec :
    table.Exec (initial F B) (finish B N (Slot.table F B) []) (tablePrice k B N.size) := by
  let x := source F
  let t := push (Slot.table F B) []
  have c : start.Exec (initial F B) (frame B N 0 x []) (3*(zeros B).length+4) := by
    unfold frame
    rw [num_zero]
    exact Block.copy_exec _ _ (by decide) rfl rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have h := loop_exec F pos width room den 0 (k+1) (by omega) []
  dsimp only at h
  rw [←List.range_eq_range',Nat.zero_add] at h
  have erase : (Block.clear Port.counter).Exec (frame B N (k+1) [] t)
      (mem B N [] t [] [] [] [] []) ((num B (k+1)).length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have last : send.Exec (mem B N [] t [] [] [] [] [])
      (finish B N (Slot.table F B) []) (t.length+1) := by
    have g := Flip.run t []
    rw [show t.reverse++[]=Slot.table F B by simp [t,push]] at g
    exact tabLink.invoke Flip.stopped g
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  refine (((c.seq h).seq erase).seq last).mono ?_
  simp only [tablePrice,t,push,List.append_nil,List.length_reverse,Slot.table_size,num_length,zeros_length]
  omega

end Prepare
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Prepare.table_exec
