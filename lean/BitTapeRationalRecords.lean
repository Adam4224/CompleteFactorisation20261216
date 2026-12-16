module

public import BitTapeRationalAtom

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

open MainInternalRequestLoop (Atom)
open BitFlagEntries (RowWord)
open PrivateWordProduct (Records)

def record := (getMult.seq allAtoms).seq (Block.clear .mult)
def records := Each.block record .src
def recordPrice (B n : ℕ) := 4*B+7+B*(atomPrice B n+2)

variable (F : Family N k) (j : ℕ)

def recordTerms (j : ℕ) (r : RowWord) := (r.2.map (terms j r.1.2)).flatten

theorem record_exec (pos : 0<N) (width : 0<B) (r : RowWord)
    (fit : (stream line (summary r)).length≤B) :
    stage F B (den F B j) [] record (stream line (summary r))
      (tape F.keyResidue B (recordTerms j r)) (recordPrice B N.size) := by
  let m := r.1.2
  let x := stream (many atoms) (r.2.map coordinates)
  let y := tape F.keyResidue B (recordTerms j r)
  let D := den F B j
  rw [line,summary,pair_eq,List.length_append,nat_length] at fit
  have hm : m.size≤B := by unfold m;omega
  have hx : x.length≤B := by unfold x;omega
  intro s o
  have get : getMult.Exec (mem F B D [] (stream nat m++(x++s)) o)
      (mem F B D (times B m) (x++s) o) (3*B+3) :=
    multLink.invoke Parse.stopped (Parse.run _ hm) (by intro i;cases i <;> rfl)
      (by intro i;cases i <;> rfl) (by intro i h;cases i <;> first | rfl | cases h)
  have h := allAtoms_exec F j pos width (Nat.size_le.mp hm) r.2 hx s o
  have wipe : (Block.clear Port.mult).Exec (mem F B D (times B m) s (push y o))
      (mem F B D [] s (push y o)) ((num B m).length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  rw [line,summary,pair_eq,List.append_assoc]
  refine ((get.seq h).seq wipe).mono ?_
  have hle := Nat.mul_le_mul_right (atomPrice B N.size+2) hx
  unfold x at hle
  rw [num_length,recordPrice]
  omega

theorem records_exec (pos : 0<N) (width : 0<B) (rs : Records)
    (fit : (stream (many line) (rs.map summary)).length≤B) :
    stage F B (den F B j) [] records (stream (many line) (rs.map summary))
      (tape F.keyResidue B (NativePhysicalExponents.entries j rs))
      ((stream (many line) (rs.map summary)).length*(recordPrice B N.size+2)) := by
  have h := walk (F:=F) (B:=B) (P:=record) (D:=den F B j) (M:=[])
    line summary (fun r=>tape F.keyResidue B (recordTerms j r)) (recordPrice B N.size)
    (fun r hr=>(record_exec F j pos width r hr).mono (by rw [Nat.succ_mul];omega)) rs fit
  have eq : tape F.keyResidue B (NativePhysicalExponents.entries j rs) =
      rs.flatMap (fun r=>tape F.keyResidue B (recordTerms j r)) := by
    clear h fit
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [NativePhysicalExponents.entries,tape_append,ih,List.flatMap_cons]
      rfl
  rw [eq]
  exact h

end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.records_exec
