module

public import NativeSparseIdealEntries

@[expose] public section

/-! Astra 6.2. Produce the extra printed columns from the same physical row
records used for the certificate columns. -/
noncomputable section
namespace NativePrintedExtras

open NativeInitializedField NativeMixedLedger NativeFixedLedger
open NativeSparseIdealEntries Finset
open PrintedPublicMatrixLayout
open MainInternalRequestLoop (Atom Word)
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {N raw k : ℕ} (A : Archive raw k) (F : Family N k)

abbrev MatrixKey := PrintedPublicMatrixLayout.Key (FieldSlot k) FifthSignedSourceWord.RationalKey F.Probe

def normEntries (ws : PrivateWordProduct.Records) : List (ℕ×ℕ) :=
  (ws.map fun record =>
    (record.2.map fun a =>
      a.algebraic.map fun (p,e) => (p,record.1.2*e)).flatten).flatten

def normPrimes : Finset ℕ := (univ : Finset A.Row).biUnion
  fun r => ((normEntries (A.record r)).map Prod.fst).toFinset

def normExponent (ws : PrivateWordProduct.Records) (p : ℕ) : ℕ :=
  ((normEntries ws).map fun e => if e.1=p then e.2 else 0).sum

def occurrences (ws : PrivateWordProduct.Records) : ℕ :=
  (ws.map fun w => w.1.2 * w.2.length).sum

def negativeOccurrences (j : FieldSlot k) (ws : PrivateWordProduct.Records) : ℕ :=
  (ws.map fun w => w.1.2 *
    (w.2.filter fun a => FieldIncidences.evaluation (F.proposal j).form a.point < 0).length).sum

def privateTag : RowKey raw → Bool
  | .inl _ => true
  | .inr _ => false

def extra (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p => p.1.1)).Nodup) :
    Extra (FieldSlot k) (RowKey raw) where
  normPrimes := normPrimes A
  norm r p := NativeFixedProblem.extend (NativeFixedLedger.Archive.rowEmbed A pu au)
    (fun x => normExponent (A.record x) p) 0 r
  normNegative :=
    NativeFixedProblem.extend (NativeFixedLedger.Archive.rowEmbed A pu au)
      (fun x => decide (negativeOccurrences F (A.origin x) (A.record x) % 2 = 1)) false
  occurrences r j := NativeFixedProblem.extend (NativeFixedLedger.Archive.rowEmbed A pu au)
    (fun x => if A.origin x = j then occurrences (A.record x) else 0) 0 r
  isPrivate := privateTag

def emittedNorm (ws : PrivateWordProduct.Records) : List (MatrixKey F×ZMod 2) :=
  (normEntries ws).map fun z => (.normPrime z.1,z.2)

def emittedTail (r : A.Row) (pu : (A.privateRows.map Prod.fst).Nodup)
    (au : (A.pivotRows.map (fun p => p.1.1)).Nodup) : List (MatrixKey F×ZMod 2) :=
  [(.occurrence (A.origin r),occurrences (A.record r)),
   (.normSign,negativeOccurrences F (A.origin r) (A.record r)),
   (.privateParity,if privateTag (NativeFixedLedger.Archive.rowEmbed A pu au r) then 1 else 0)]

theorem norm_bit (ws : PrivateWordProduct.Records) (p : ℕ) :
    atKey (emittedNorm F ws) (.normPrime p) = (normExponent ws p : ZMod 2) := by
  unfold emittedNorm normExponent atKey
  rw [List.map_map]
  change _ = (Nat.castRingHom (ZMod 2)) _
  rw [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  by_cases e : z.1=p <;> simp [e]

theorem norm_key (r : A.Row) {p : ℕ} {e : ℕ} (found : (p,e) ∈ normEntries (A.record r)) :
    p ∈ normPrimes A := by
  apply mem_biUnion.mpr
  exact ⟨r,mem_univ _,List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p,e),found,rfl⟩)⟩

private theorem parity (e : ℕ) : (if decide (e%2=1) then (1:ZMod 2) else 0) = (e:ZMod 2) := by
  rw [← ZMod.natCast_mod e 2]
  have lt : e%2<2 := Nat.mod_lt _ (by decide)
  have cases : e%2=0 ∨ e%2=1 := by omega
  rcases cases with h|h <;> simp [h]

theorem extra_norm [NeZero N] (value : Fin raw → ZMod N) (r : A.Row)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p => p.1.1)).Nodup)
    (p : ℕ) :
    bit (NativeFixedLedger.Archive.fixed A F value pu au) (extra A F pu au)
      (NativeFixedLedger.Archive.rowEmbed A pu au r) (.normPrime p) =
      atKey (emittedNorm F (A.record r)) (.normPrime p) := by
  rw [norm_bit]
  simp only [bit,extra,NativeFixedProblem.extend_image]

theorem extra_occurrence [NeZero N] (value : Fin raw → ZMod N) (r : A.Row)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p => p.1.1)).Nodup)
    (j : FieldSlot k) :
    bit (NativeFixedLedger.Archive.fixed A F value pu au) (extra A F pu au)
      (NativeFixedLedger.Archive.rowEmbed A pu au r) (.occurrence j) =
      atKey (emittedTail A F r pu au) (.occurrence j) := by
  simp only [bit,extra,NativeFixedProblem.extend_image,emittedTail,cons_key]
  by_cases h : A.origin r=j <;> simp [h,atKey]

theorem extra_sign [NeZero N] (value : Fin raw → ZMod N) (r : A.Row)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p => p.1.1)).Nodup) :
    bit (NativeFixedLedger.Archive.fixed A F value pu au) (extra A F pu au)
      (NativeFixedLedger.Archive.rowEmbed A pu au r) .normSign =
      atKey (emittedTail A F r pu au) .normSign := by
  simp only [bit,extra,NativeFixedProblem.extend_image,emittedTail,cons_key,parity]
  simp [atKey]

theorem extra_private [NeZero N] (value : Fin raw → ZMod N) (r : A.Row)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p => p.1.1)).Nodup) :
    bit (NativeFixedLedger.Archive.fixed A F value pu au) (extra A F pu au)
      (NativeFixedLedger.Archive.rowEmbed A pu au r) .privateParity =
      atKey (emittedTail A F r pu au) .privateParity := by
  simp [bit,extra,emittedTail,atKey]
  exact ite_cond_congr rfl

end NativePrintedExtras
