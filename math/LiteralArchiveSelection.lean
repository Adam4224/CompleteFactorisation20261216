module

public import LiteralPhysicalFieldData
public import RetainedBitPreparation

@[expose] public section

/-! Astra 6.2. A literal pass through retained rows and pivots uses the
selected row bits to choose the original word multiplicities. -/
namespace LiteralArchiveSelection
open NativeMixedLedger NativeFixedLedger Finset
open NativeRetainedField
open scoped BigOperators
set_option maxHeartbeats 5300000
set_option maxRecDepth 18000

variable {raw k : ℕ} (A : Archive raw k)

def picked (keep : A.Row→Bool) : List A.Row :=
  (RetainedBitPreparation.orderedRows A).filter keep

theorem ordered_mem (r : A.Row) : r∈RetainedBitPreparation.orderedRows A := by
  cases r <;> simp [RetainedBitPreparation.orderedRows]

theorem ordered_nodup : (RetainedBitPreparation.orderedRows A).Nodup := by
  unfold RetainedBitPreparation.orderedRows
  have a : ((List.finRange A.privateRows.length).map (@Sum.inl _ (Fin A.pivotRows.length))).Nodup :=
    (List.nodup_finRange _).map (fun _ _ h=>Sum.inl.inj h)
  have b : ((List.finRange A.pivotRows.length).map (@Sum.inr (Fin A.privateRows.length) _)).Nodup :=
    (List.nodup_finRange _).map (fun _ _ h=>Sum.inr.inj h)
  rw [List.nodup_append]
  refine ⟨a,b,?_⟩
  intro i hi j hj same
  obtain ⟨x,_,eq⟩ := List.mem_map.mp hi
  obtain ⟨y,_,eq'⟩ := List.mem_map.mp hj
  exact Sum.inl_ne_inr (eq.trans (same.trans eq'.symm))

theorem picked_nodup (keep : A.Row→Bool) : (picked A keep).Nodup :=
  (ordered_nodup A).filter _

@[simp] theorem mem_picked (keep : A.Row→Bool) (r : A.Row) : r∈picked A keep ↔ keep r=true := by
  simp only [picked,List.mem_filter,ordered_mem,true_and]

open scoped Classical

noncomputable abbrev chosen (keep : A.Row→Bool) : Finset A.Row :=
  Finset.univ.filter (fun r=>keep r=true)

theorem picked_set (keep : A.Row→Bool) : (picked A keep).toFinset=chosen A keep := by
  ext r
  simp only [List.mem_toFinset,mem_picked,mem_filter,mem_univ,true_and]

def gather (keep : A.Row→Bool) (j : FieldSlot k) : PrivateWordProduct.Records :=
  (picked A keep).flatMap (A.fieldRecord j)

def rationalTerms (keep : A.Row→Bool) : List (FifthSignedSourceWord.RationalKey × ℤ) :=
  (picked A keep).flatMap (fun r=>NativePhysicalExponents.entries (slotID (A.origin r)) (A.record r))

theorem gather_fold {R : Type*} [CommMonoid R] (val : MainInternalRequestLoop.Atom→R)
    (keep : A.Row→Bool) (j : FieldSlot k) :
    ((LiteralPhysicalFieldData.copies (gather A keep j)).map val).prod =
      ∏ r∈chosen A keep,∏ i : RecordIndex (A.fieldRecord j r),
        val (recordAtom (A.fieldRecord j r) i) ^ recordMultiplicity (A.fieldRecord j r) i := by
  have concat (a b : PrivateWordProduct.Records) :
      LiteralPhysicalFieldData.copies (a++b) =
        LiteralPhysicalFieldData.copies a ++ LiteralPhysicalFieldData.copies b := by
    simp only [LiteralPhysicalFieldData.copies,List.map_append,List.flatten_append]
  have fold (rows : List A.Row) :
      ((LiteralPhysicalFieldData.copies (rows.flatMap (A.fieldRecord j))).map val).prod =
        (rows.map (fun r=>( (LiteralPhysicalFieldData.copies (A.fieldRecord j r)).map val).prod)).prod := by
    induction rows with
    | nil => rfl
    | cons r rows ih =>
      rw [List.flatMap_cons,concat,List.map_append,List.prod_append,ih,List.map_cons,List.prod_cons]
  rw [gather,fold]
  have same (r : A.Row) := LiteralPhysicalFieldData.copies_prod val (A.fieldRecord j r)
  simp only [same]
  rw [←picked_set A keep,List.prod_toFinset _ (picked_nodup A keep)]

theorem gather_atoms {R : Type*} [CommMonoid R] (val : MainInternalRequestLoop.Atom→R)
    (keep : A.Row→Bool) (j : FieldSlot k) :
    ((LiteralPhysicalFieldData.copies (gather A keep j)).map val).prod =
      ∏ i : A.Atom j, val (A.atomAt j i) ^
        (if keep i.1 then recordMultiplicity (A.fieldRecord j i.1) i.2 else 0) := by
  rw [gather_fold,←Finset.univ_sigma_univ,Finset.prod_sigma]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro r _
  by_cases h : keep r=true
  · simp [h,Archive.atomAt]
  · simp [h,Archive.atomAt]

theorem exponent (keep : A.Row→Bool) (j : FieldSlot k) (i : A.Atom j) :
    SelectedColumnParity.exponent (chosen A keep) (fun r=>A.exponent r j) i =
      if keep i.1 then (recordMultiplicity (A.fieldRecord j i.1) i.2:ℤ) else 0 := by
  unfold SelectedColumnParity.exponent Archive.exponent
  by_cases h : keep i.1=true
  · rw [Finset.sum_eq_single i.1]
    · simp only [if_pos rfl,if_pos h,if_true]
    · intro r _ ne
      simp only [if_neg (Ne.symm ne)]
    · intro no
      exact (no (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro r hr
    have keep_r := (mem_filter.mp hr).2
    have ne : i.1≠r := fun eq => h (eq.symm ▸ keep_r)
    exact if_neg ne

theorem rational_terms (keep : A.Row→Bool) (key : FifthSignedSourceWord.RationalKey) :
    PrintedPublicMatrixLayout.exponentVector (rationalTerms A keep) key =
      ∑ r∈chosen A keep, A.sparse r key := by
  have join (a b : List (FifthSignedSourceWord.RationalKey×ℤ)) :
      (PrintedPublicMatrixLayout.exponentVector (a++b)) =
        PrintedPublicMatrixLayout.exponentVector a+PrintedPublicMatrixLayout.exponentVector b := by
    induction a with
    | nil => simp [PrintedPublicMatrixLayout.exponentVector]
    | cons x xs ih => simp [PrintedPublicMatrixLayout.exponentVector,ih,add_assoc]
  have unfoldSum (rows : List A.Row) :
      PrintedPublicMatrixLayout.exponentVector
        (rows.flatMap (fun r=>NativePhysicalExponents.entries (slotID (A.origin r)) (A.record r))) key =
      (rows.map (fun r=>A.sparse r key)).sum := by
    induction rows with
    | nil => simp [PrintedPublicMatrixLayout.exponentVector]
    | cons r rest ih =>
      rw [List.flatMap_cons,join,Finsupp.add_apply,ih,List.map_cons,List.sum_cons]
      rfl
  rw [rationalTerms,unfoldSum,←picked_set A keep,List.sum_toFinset _ (picked_nodup A keep)]

end LiteralArchiveSelection
set_option linter.hashCommand false in
#print axioms LiteralArchiveSelection.gather_atoms
