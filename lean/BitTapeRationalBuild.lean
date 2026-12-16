module

public import BitTapeRationalRecords

@[expose] public section

/-! Read the selected records in their original order. No information
about whether the sparse trial succeeded is needed here. -/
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

open Pick.Content (body view)
open Pick (bodies)
open ScaleRun (maskRow)

def read := (getPrime.seq getSlot).seq records
def row := (read.seq (Block.clear .denom)).seq Skip.one
def program := row.loop .src
def rowPrice (k B n : ℕ) :=
  3*B+3+Slot.price k B n+B*(recordPrice B n+2)+(B+B+2*n+5)+7
def price (k B n count : ℕ) := count*(rowPrice k B n+2)+1

variable {raw : ℕ} (F : Family N k) (A : Archive raw k)

theorem lookup (i : A.Row) (room : k<2^B) (s t : L) :
    let j := slotID (A.origin i)
    (getPrime.seq getSlot).Exec
      (mem F B [] [] (stream nat j++s) t)
      (mem F B (den F B j) [] s t) (3*B+3+1+Slot.price k B N.size) := by
  intro j
  have le : j≤k := by
    unfold j
    cases A.origin i with
    | none => exact Nat.zero_le _
    | some a => exact a.isLt
  have a := getPrime_exec F [] [] s t (Nat.size_le.mpr (le.trans_lt room))
  exact a.seq (slotLink.invoke Slot.stopped (Slot.run F room le)
    (by intro p;cases p <;> rfl) (by intro p;cases p <;> rfl)
    (by intro p h;cases p <;> first | rfl | cases h))

def localTerms (i : A.Row) :=
  NativePhysicalExponents.entries (slotID (A.origin i)) (A.record i)

theorem row_exec (pos : 0<N) (width : 0<B) (room : k<2^B) (i : A.Row)
    (fit : (body A i).length≤B) :
    stage F B [] [] row (maskRow (body A i)) (tape F.keyResidue B (localTerms A i))
      (rowPrice k B N.size) := by
  let j := slotID (A.origin i)
  let y := stream (many line) ((A.record i).map summary)
  have eq : maskRow (body A i) = (stream nat j++y)++[.last] := by
    change stream bundle (view A i)++[.last]=_
    rw [bundle,view,pair_eq]
  have le : y.length≤B := by
    have h := congrArg List.length eq
    simp only [maskRow,bits,List.length_append,List.length_map,List.length_singleton] at h
    omega
  intro s t
  let o := push (tape F.keyResidue B (localTerms A i)) t
  have a := lookup F A i room (y++ .last::s) t
  have b := records_exec F j pos width (A.record i) le (.last::s) t
  have g : (Block.clear Port.denom).Exec (mem F B (den F B j) [] (.last::s) o)
      (mem F B [] [] (.last::s) o) ((den F B j).length+2) :=
    Block.clear_exec _ rfl rfl (by intro p h;cases p <;> first | rfl | exact (h rfl).elim)
  have u : Runs Skip.rule .take (fun _=>.last::s) .done (fun _=>s) 1 :=
    .one rfl (by intro p;cases p;rfl)
  have v : Skip.one.Exec (mem F B [] [] (.last::s) o) (mem F B [] [] s o) 1 :=
    Skip.link.invoke Skip.stopped u (by intro p;cases p;rfl) (by intro p;cases p;rfl)
      (by intro p h;cases p <;> first | rfl | cases h)
  rw [eq,List.append_assoc,List.append_assoc,List.singleton_append]
  refine (((a.seq b).seq g).seq v).mono ?_
  have hle := Nat.mul_le_mul_right (recordPrice B N.size+2) le
  unfold y at hle
  rw [den,annotation_length,rowPrice]
  omega

theorem exec (pos : 0<N) (width : 0<B) (room : k<2^B) (ids : List A.Row)
    (fit : ∀ i∈ids,(body A i).length≤B) (t : L) :
    program.Exec (mem F B [] [] (bodies (body A) ids) t)
      (mem F B [] [] [] (push (tape F.keyResidue B (BitPublicBackendReserve.entries A ids)) t))
      (price k B N.size ids.length) := by
  induction ids generalizing t with
  | nil =>
    rw [price,List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact Block.exit row (m:=mem F B [] [] [] t) (i:=.src) rfl
  | cons i ids ih =>
    have a := row_exec F A pos width room i (fit i List.mem_cons_self) (bodies (body A) ids) t
    have b := ih (fun j hj=>fit j (List.mem_cons_of_mem _ hj)) (push (tape F.keyResidue B (localTerms A i)) t)
    have ne : (mem F B [] [] (maskRow (body A i)++bodies (body A) ids) t) .src ≠ [] := by
      change maskRow (body A i)++bodies (body A) ids ≠ []
      simp [maskRow]
    rw [BitPublicBackendReserve.entries,List.flatMap_cons,tape_append,push_append]
    exact (a.iter ne b).mono (by rw [price,price,List.length_cons,Nat.succ_mul];omega)

end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.exec
