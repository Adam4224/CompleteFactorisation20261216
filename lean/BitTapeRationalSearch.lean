module

public import BitTapeRationalSlot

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

variable (F : Family N k) (B : ℕ)
def record (i : ℕ) := num B i ++ annotation F.keyResidue B (.denominator i) ++ [.last]
def table := (List.range (k+1)).flatMap (record F B)
def itemPrice (B n : ℕ) := 3*B+3*(B+B+2*n+5)+5
def price (k B n : ℕ) := (k+1)*itemPrice B n

theorem table_size :
    (table F B).length = (k+1)*(B+(B+B+2*N.size+5)+1) := by
  have h (xs : List ℕ) :
      (xs.flatMap (record F B)).length = xs.length*(B+(B+B+2*N.size+5)+1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul xs.length,Nat.add_comm]
      simp only [record,List.length_append,num_length,annotation_length,List.length_singleton]
  rw [table,h,List.length_range]

variable {B}
theorem seek (ys : List ℕ) (hit : j∈ys) (fits : ∀ i∈ys,i<2^B) (r : L) :
    Runs rule (.scan true) (bank (num B j) (ys.flatMap (record F B)) [] [] r []) .done
      (bank [] (push r (ys.flatMap (record F B))) (annotation F.keyResidue B (.denominator j)) [] [] [])
      (ys.length*itemPrice B N.size+r.length) := by
  induction ys generalizing r with
  | nil => cases hit
  | cons i ys ih =>
    let a := annotation F.keyResidue B (.denominator i)
    let tail := ys.flatMap (record F B)
    have eq : ((i::ys).flatMap (record F B)) = num B i ++ (a ++ .last::tail) := by
      rw [List.flatMap_cons,record,List.append_assoc,List.append_assoc,List.singleton_append]
    rw [eq,List.length_cons,Nat.succ_mul]
    have c := compare (num B j) (num B i) (by simp) (a ++ .last::tail) r
    by_cases e : j=i
    · subst j
      simp only [ite_true] at c
      have h := (((c.trans (collect a (annotation_no_last _ _ _) tail _ [])).trans
        (send _ _ _ _)).trans (restore _ _ _))
      simp only [push,List.append_nil,List.reverse_append,List.reverse_reverse,List.length_append,
        List.length_reverse,a,annotation_length,num_length,List.append_assoc] at h ⊢
      exact h.mono (by unfold itemPrice;omega)
    · have ne : num B j ≠ num B i := by
        intro same
        apply e
        apply Merge.low_inj (fits _ hit) (fits _ List.mem_cons_self)
        exact List.map_injective_iff.mpr (show Function.Injective Cell.bit from fun _ _ h=>Cell.bit.inj h) same
      simp only [ne,ite_false] at c
      have t := ih ((List.mem_cons.mp hit).resolve_left e)
        (fun z hz=>fits _ (List.mem_cons_of_mem _ hz)) (.last :: push a (push (num B i) r))
      have h := (c.trans (skip a (annotation_no_last _ _ _) _ tail _)).trans t
      simp only [push,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.length_append,
        List.length_cons,List.length_reverse,a,annotation_length,num_length,
        List.append_assoc,List.singleton_append] at h ⊢
      exact h.mono (by unfold itemPrice;omega)

theorem run (fits : k<2^B) (hit : j≤k) :
    Runs rule (.scan true) (bank (num B j) (table F B) [] [] [] []) .done
      (bank [] (table F B) (annotation F.keyResidue B (.denominator j)) [] [] [])
      (price k B N.size) := by
  have h := seek F (List.range (k+1)) (List.mem_range.mpr (Nat.lt_succ_of_le hit))
    (B:=B) (fun i hi=>(Nat.le_of_lt_succ (List.mem_range.mp hi)).trans_lt fits) []
  rw [List.length_range,List.length_nil,Nat.add_zero] at h
  exact h

end Slot
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Slot.run
