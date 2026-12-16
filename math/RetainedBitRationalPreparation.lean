module

public import RetainedBitPreparation

@[expose] public section

/-! Astra 6.2. Rational contributions can be streamed in signed word
order. Sorting and parity coalescing remove the same keys as the
sparse exponent-vector certificate. -/
noncomputable section
namespace RetainedBitRationalPreparation
open NativeMixedLedger NativeSparseIdealEntries NativePrintedExtras NativeObservedArchive
open RetainedBitPreparation PublicDependencyLedger
open FifthSignedSourceWord (RationalKey)
open scoped Classical
set_option maxHeartbeats 4000000

variable {N k : ℕ} [NeZero N] (F : Family N k)

def rawRational (j : FieldSlot k) (ws : PrivateWordProduct.Records) : List (MatrixKey F×ZMod 2) :=
  (NativePhysicalExponents.entries (slotID j) ws).map (fun e=>(.certificate (.rational e.1),e.2))

private theorem raw_rational_at (b : RationalKey) (xs : List (RationalKey×ℤ)) :
    atKey (xs.map (fun e=>((.certificate (.rational e.1),e.2) : MatrixKey F×ZMod 2)))
      (.certificate (.rational b)) = (PrintedPublicMatrixLayout.exponentVector xs b : ZMod 2) := by
  induction xs with
  | nil => simp [atKey,PrintedPublicMatrixLayout.exponentVector]
  | cons e xs ih =>
    obtain ⟨a,z⟩ := e
    simp only [List.map_cons,atKey,List.sum_cons,PrintedPublicMatrixLayout.exponentVector,
      Finsupp.add_apply,Int.cast_add,PrintedPublicMatrixLayout.Key.certificate.injEq,Key.rational.injEq] at ih ⊢
    rw [ih,Finsupp.single_apply]
    by_cases eq : a=b
    · simp [eq]
    · simp [eq,Ne.symm eq]

private theorem compact_rational_at (j : FieldSlot k) (ws : PrivateWordProduct.Records) (b : RationalKey) :
    atKey (rational F j ws) (.certificate (.rational b))=
      (NativePhysicalExponents.sparse (slotID j) ws b : ZMod 2) := by
  unfold rational atKey
  rw [List.map_map,←List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ diff
    simp [Function.comp_apply,diff]
  · intro no
    simp [Finsupp.notMem_support_iff.mp no]

theorem rational_weights (j : FieldSlot k) (ws : PrivateWordProduct.Records) (c : MatrixKey F) :
    atKey (rawRational F j ws) c=atKey (rational F j ws) c := by
  cases c with
  | certificate a =>
    cases a with
    | rational b =>
      rw [rawRational,raw_rational_at,compact_rational_at,NativePhysicalExponents.sparse]
    | ideal x y =>
      simp [rawRational,rational,atKey,List.map_map,Function.comp_def]
    | probe x y =>
      simp [rawRational,rational,atKey,List.map_map,Function.comp_def]
  | occurrence x =>
    simp [rawRational,rational,atKey,List.map_map,Function.comp_def]
  | normPrime p =>
    simp [rawRational,rational,atKey,List.map_map,Function.comp_def]
  | normSign =>
    simp [rawRational,rational,atKey,List.map_map,Function.comp_def]
  | privateParity =>
    simp [rawRational,rational,atKey,List.map_map,Function.comp_def]

def emit (j : FieldSlot k) (ws : PrivateWordProduct.Records) (privateBit : Bool) :
    List (MatrixKey F×ZMod 2) :=
  rawRational F j ws ++ ideal F j ws ++ probe F j ws ++ emittedNorm F ws ++
    ([((.occurrence j : MatrixKey F),occurrences ws),
      (.normSign,negativeOccurrences F j ws),
      (.privateParity,if privateBit then 1 else 0)] : List (MatrixKey F×ZMod 2))

theorem emit_weights (j : FieldSlot k) (ws : PrivateWordProduct.Records) (privateBit : Bool)
    (c : MatrixKey F) :
    atKey (emit F j ws privateBit) c=atKey (row F j ws privateBit) c := by
  unfold emit row
  simp only [append_key,rational_weights]

private theorem flag_sort {X : Type*} (code : X→ℕ) (xs : List (X×ZMod 2)) :
    (SparseParityRuns.flags code xs).Pairwise (fun a b=>code a≤code b) := by
  letI : Std.Total (fun a b : X×ZMod 2=>code a.1≤code b.1) := ⟨fun a b=>le_total _ _⟩
  letI : IsTrans (X×ZMod 2) (fun a b=>code a.1≤code b.1) := ⟨fun _ _ _ h k=>h.trans k⟩
  have fo := SparseParityRuns.combined_strict code (List.pairwise_mergeSort'
    (fun a b : X×ZMod 2=>code a.1≤code b.1) xs)
  exact (fo.filter _).map Prod.fst (fun _ _ h=>h.le)

private theorem atKey_code_weight {X : Type*} (code : X→ℕ) (inj : Function.Injective code)
    (xs : List (X×ZMod 2)) (c : X) : SparseParityRuns.weight code c xs=atKey xs c := by
  unfold SparseParityRuns.weight atKey
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases h : x.1=c
  · subst c
    simp
  · simp [h,show code x.1≠code c from fun eq=>h (inj eq)]

theorem row_flags (j : FieldSlot k) (ws : PrivateWordProduct.Records) (privateBit : Bool) :
    SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount) (emit F j ws privateBit) =
      SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount) (row F j ws privateBit) := by
  let code := RetainedColumnCodes.code F.probeCount
  have inj : Function.Injective code := RetainedColumnCodes.injective F.probeCount
  letI : Std.Antisymm (fun a b : MatrixKey F=>code a≤code b) :=
    ⟨fun a b h k=>inj (Nat.le_antisymm h k)⟩
  apply List.Perm.eq_of_pairwise' (r:=fun a b=>code a≤code b) (flag_sort _ _) (flag_sort _ _)
  apply (List.perm_ext_iff_of_nodup (SparseParityRuns.flags_nodup _ _) (SparseParityRuns.flags_nodup _ _)).mpr
  intro c
  rw [SparseParityRuns.mem_flags code inj,SparseParityRuns.mem_flags code inj,
    atKey_code_weight code inj,atKey_code_weight code inj,emit_weights]

variable {raw : ℕ} (A : Archive raw k)

def expandedFlags : List (List (MatrixKey F)) :=
  A.privateRows.map (fun p=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount) (emit F none p.2 true)) ++
    A.pivotRows.map (fun p=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount)
      (emit F (some p.2.1) [(p.1,p.2.2)] false))

theorem expanded_flags : expandedFlags F A=flags A F := by
  simp only [expandedFlags,flags,row_flags]

end RetainedBitRationalPreparation
#print axioms RetainedBitRationalPreparation.expanded_flags
