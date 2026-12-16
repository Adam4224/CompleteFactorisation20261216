module

public import RetainedMatrixCompact
public import RetainedPivotMarkCore

@[expose] public section

/-! Astra 6.2. The mark bits address the actual completed private row
prefix. Neither auxiliary pivots nor unused raw slots are mark outcomes. -/
noncomputable section
namespace RetainedMatrixCompact.Input
open Finset PublicDependencyLedger PrintedPublicMatrixLayout
open KalaiCompositeRow KalaiAdaptiveTranscript MainPrivateObservedLedger
open SelectedFieldColumns RamifiedTranslation KalaiCompositeHalving
open scoped Classical BigOperators

set_option maxRecDepth 14000
set_option maxHeartbeats 2600000

variable {N : ℕ} {F B Payload Result Obs Aux : Type*} {K Atom Probe : F → Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {n : ℕ} {L : Log Obs Payload Result n}
variable (I : Input (N:=N) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)

def privateRank : Fin L.retained.length ↪ I.Rows :=
  ⟨fun i=>⟨i.val,i.isLt.trans_le (by simp [Rows,rowList])⟩,
    fun _ _ e=>Fin.ext (congrArg (fun k : I.Rows=>k.val) e)⟩

theorem row_at_mark (i : Fin L.retained.length) :
    I.rowID (I.privateRank i) = Sum.inl (L.retained.get i).1 := by
  unfold rowID fromList
  change ((L.retained.map (fun row : Fin n × Payload => (Sum.inl row.1 : Fin n ⊕ Aux))) ++ I.pivots.map Sum.inr).get
    (I.privateRank i) = _
  have valid : i.val < (L.retained.map (fun row : Fin n × Payload => (Sum.inl row.1 : Fin n ⊕ Aux))).length := by
    simpa only [List.length_map] using i.isLt
  change ((L.retained.map (fun row : Fin n × Payload => (Sum.inl row.1 : Fin n ⊕ Aux))) ++
    I.pivots.map Sum.inr)[i.val]'(by simp only [List.length_append]; omega) = _
  rw [List.getElem_append_left valid,List.getElem_map]
  rfl

theorem rank_is_private (i : Fin L.retained.length) : I.rowID (I.privateRank i) ∈ privateRows L := by
  rw [I.row_at_mark]
  apply mem_map.mpr
  refine ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨L.retained.get i,?_,rfl⟩),rfl⟩
  exact List.get_mem _ ⟨i.val,i.isLt⟩

def localPrivate : Finset I.Rows :=
  univ.map I.privateRank

theorem rank_nonprivate {i : I.Rows} (hp : ∃ a : Aux,I.rowID i=Sum.inr a) :
    i ∉ I.localPrivate := by
  rintro hi
  obtain ⟨a,ha⟩ := hp
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact Sum.inl_ne_inr ((I.row_at_mark j).symm.trans ha)

def infeasibleRanks : Finset (Fin L.retained.length) :=
  univ.filter (fun i=>¬RetainedPivotMarkCore.Feasible I.binary (I.privateRank i))

theorem failure_image :
    I.infeasibleRanks.map I.privateRank = RetainedPivotMarkCore.bad I.binary I.localPrivate := by
  ext i
  simp only [infeasibleRanks,RetainedPivotMarkCore.bad,localPrivate,mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,bad,rfl⟩
    exact ⟨⟨j,rfl⟩,bad⟩
  · rintro ⟨⟨j,rfl⟩,bad⟩
    exact ⟨j,bad,rfl⟩

theorem physical_eighth (high : Finset I.Columns) (pivot : high → I.Rows)
    («public» : ∀ p,∃ j : Aux,I.rowID (pivot p)=Sum.inr j)
    (identity : ∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0)
    (enough : 8*(Fintype.card I.Columns-high.card) ≤ L.retainedIDs.card) :
    8*I.infeasibleRanks.card ≤ Fintype.card (Fin L.retained.length) := by
  have length : L.retainedIDs.card = L.retained.length := by
    rw [Log.retainedIDs,List.toFinset_card_of_nodup I.privateNodup,List.length_map]
  have size : I.localPrivate.card = L.retained.length := by simp [localPrivate]
  rw [Fintype.card_fin,←I.infeasibleRanks.card_map I.privateRank,I.failure_image]
  refine le_trans ?_ size.le
  refine RetainedPivotMarkCore.eighth I.binary I.localPrivate high pivot (fun p=>I.rank_nonprivate («public» p))
    ?_ ((enough.trans_eq length).trans_eq size.symm)
  intro p q
  by_cases e : p=q
  · simpa only [if_pos e] using identity p q
  · simpa only [if_neg e] using identity p q

theorem mark_feasible_of_mem {rank : Fin L.retained.length} (ok : rank ∉ I.infeasibleRanks) :
    ∃ x : I.Rows → ZMod 2, x (I.privateRank rank)=1 ∧
      ∀ j,∑ i : I.Rows,x i*I.binary i j=0 := by
  have feas : RetainedPivotMarkCore.Feasible I.binary (I.privateRank rank) := by
    by_contra h
    exact ok (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨x,marked,kernel⟩ := feas
  refine ⟨x,marked,fun j=>?_⟩
  simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,Matrix.transpose_apply,dotProduct,Pi.zero_apply,mul_comm]
    using congrFun kernel j

end RetainedMatrixCompact.Input

#print axioms RetainedMatrixCompact.Input.physical_eighth
#print axioms RetainedMatrixCompact.Input.mark_feasible_of_mem
