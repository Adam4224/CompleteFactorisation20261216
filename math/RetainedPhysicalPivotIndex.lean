module

public import RetainedMatrixCompact
public import PhysicalPivotRows

@[expose] public section

/-! Astra 6.2. The exact high rational columns of the compact solver
are certified by the unique returned auxiliary pivot for each request
in the actual retained private records. -/
noncomputable section
namespace RetainedPhysicalPivotIndex
open Finset KalaiAdaptiveTranscript PrivateWordProduct MainInternalRequestLoop
open FifthSignedSourceWord RetainedMatrixCompact PrintedPublicMatrixLayout
open PhysicalPivotPool RetainedPivotQueue
open AuxiliaryExecutedFrame AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryPrintedFieldSupply
open scoped Classical BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {N n : ℕ} {Obs Result F : Type*} {K Atom Probe : F→Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {L : Log Obs Records Result n}
variable (I : Input (N:=N) (F:=F) (B:=RationalKey) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=ℕ) L)

def primeKey (p : ℕ) : PrintedPublicMatrixLayout.Key F RationalKey Probe :=
  .certificate (.rational (.prime p))

theorem primeKey_inj : Function.Injective (primeKey (F:=F) (Probe:=Probe)) := by
  intro p q same
  cases same
  rfl

private theorem baseCap_eq (N : ℕ) : AuxiliaryExecutedFrame.baseCap N=2^FifthWindowCase.baseBits N := by
  have val : a=(9614997/10000000:ℝ) := by
    norm_num [a,baseLevel,AuxiliaryPrintedProfile.units,OneNorm.Auxiliary.base,OneNorm.Auxiliary.scale]
  unfold AuxiliaryExecutedFrame.baseCap AuxiliaryPrintedScales.alphabet AuxiliaryPrintedScales.bits
  rw [val]
  rfl

theorem auxiliary_index {p : ℕ} (queued : p∈I.pivots) :
    ∃ i : I.Rows,I.rowID i=Sum.inr p := by
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp (auxiliary_mem.mpr queued : Sum.inr p∈rowList L I.pivots)
  exact ⟨i,eq⟩

theorem compact_index {c : PrintedPublicMatrixLayout.Key F RationalKey Probe} (live : c∈I.live) :
    ∃ j : I.Columns,I.columnID j=c := List.mem_iff_get.mp live

section Actual
variable {Pool : Type} [Fintype Pool] (field : Pool→FieldData) (fields : List Pool)
  (book : Book field N L) (ids : Pool→ℕ)
variable (lead : ∀ f∈fields,(field f).form (Fin.last (field f).degree)∣(field f).bad)
variable {ws : List ((ℕ×ℕ)×(Pool×Word))}
variable (ret : execute field N fields L book=.row ws)

include lead ret in
/-- The ledger's exponent for this signed auxiliary word is the
quantity actually checked in the auxiliary high-prime identity. -/
theorem original_bits
    (bindings : ∀ pe f W,(pe,f,W)∈ws → ∀ p,
      I.ledger.er (Sum.inr pe.1) (.prime p) =
        exponentVector ((W.map (correction (ids f))).flatten) (.prime p))
    (p q : ℕ) (hp : p∈demanded N L) (hq : q∈demanded N L) :
    bit I.ledger (extraFromLog I.extra) (Sum.inr p) (primeKey q) =
      if q=p then 1 else 0 := by
  have qbig : AuxiliaryExecutedFrame.baseCap N<q := by
    rw [baseCap_eq]
    exact ((demand_iff N L q).mp hq).1
  obtain ⟨e,⟨inList,tag⟩,_⟩ := PhysicalPivotRows.one_for_each field fields L book ret p hp
  obtain ⟨pe,f,W⟩ := e
  have printed := (PhysicalPivotRows.columns field fields L book ids lead ret pe f W inList).1 q qbig
  simp only at tag
  change (I.ledger.er (Sum.inr p) (.prime q):ZMod 2)=_
  rw [←tag,bindings pe f W inList q]
  by_cases yes : q=pe.1
  · simpa only [if_pos yes] using printed
  · simpa only [if_neg yes] using printed

theorem indexed (requests : List ℕ) (nodup : requests.Nodup)
    (queued : ∀p∈requests,p∈I.pivots)
    (cover : ∀ p∈I.pivots,∀ key,I.ledger.er (Sum.inr p) key≠0 → key∈I.ledger.base)
    (bits : ∀p∈requests,∀q∈requests,
      bit I.ledger (extraFromLog I.extra) (Sum.inr p) (primeKey q)=if q=p then 1 else 0) :
    ∃ (high : Finset I.Columns) (pivot : high→I.Rows),
      high.card=requests.length ∧
      (∀ p,∃ j : ℕ,I.rowID (pivot p)=Sum.inr j) ∧
      (∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0) := by
  let D := requests.toFinset
  have asked (p : D) : p.val∈requests := List.mem_toFinset.mp p.property
  have rowExit (p : D) : ∃ i : I.Rows,I.rowID i=Sum.inr p.val :=
    auxiliary_index I (queued p (asked p))
  have one (p : D) : bit I.ledger (extraFromLog I.extra) (Sum.inr p.val) (primeKey p.val)=1 := by
    simpa using bits p (asked p) p (asked p)
  have colExit (p : D) : ∃ j : I.Columns,I.columnID j=primeKey p.val := by
    have base : RationalKey.prime p.val∈I.ledger.base := by
      apply cover p (queued p (asked p)) _ 
      intro zero
      have z := one p
      change (I.ledger.er (Sum.inr p.val) (.prime p.val):ZMod 2)=1 at z
      rw [zero,Int.cast_zero] at z
      exact zero_ne_one z
    have allKeys : primeKey p.val∈keys I.ledger (extraFromLog I.extra) := by
      unfold primeKey keys
      exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image_of_mem _ (I.ledger.rationalKey base))))
    obtain ⟨i,eq⟩ := rowExit p
    apply compact_index I
    exact I.mem_live.mpr ⟨allKeys,Sum.inr p.val,eq ▸ I.rowID_mem i,fun z=>zero_ne_one (z.symm.trans (one p))⟩
  let col : D ↪ I.Columns := ⟨fun p=>(colExit p).choose,by
    intro p q e
    apply Subtype.ext
    exact primeKey_inj ((colExit p).choose_spec.symm.trans ((congrArg I.columnID e).trans (colExit q).choose_spec))⟩
  let high := (univ : Finset D).map col
  have back (j : high) : ∃ p : D,col p=j.val := by
    obtain ⟨p,_,e⟩ := mem_map.mp j.property
    exact ⟨p,e⟩
  let pTag (j : high) := (back j).choose
  let pivot (j : high) : I.Rows := (rowExit (pTag j)).choose
  have rowID (j : high) : I.rowID (pivot j)=Sum.inr (pTag j).val :=
    (rowExit (pTag j)).choose_spec
  have colID (j : high) : I.columnID j=primeKey (pTag j).val := by
    have eq : col (pTag j)=j.val := (back j).choose_spec
    exact (congrArg I.columnID eq).symm.trans (colExit (pTag j)).choose_spec
  refine ⟨high,pivot,?_,fun j=>⟨(pTag j).val,rowID j⟩,?_⟩
  · simp only [high,card_map,card_univ,Fintype.card_coe,D,List.toFinset_card_of_nodup nodup]
  · intro j k
    change bit I.ledger (extraFromLog I.extra) (I.rowID (pivot j)) (I.columnID k)=_
    rw [rowID,colID]
    have h := bits (pTag j) (asked _) (pTag k) (asked _)
    by_cases e : j=k
    · subst k
      simpa only [if_pos rfl] using h
    · have different : (pTag k).val≠(pTag j).val := by
        intro eq
        apply e
        apply Subtype.ext
        exact ((back j).choose_spec.symm.trans (congrArg col (Subtype.ext eq.symm))).trans (back k).choose_spec
      simpa only [if_neg e,if_neg different] using h

include lead ret in
theorem actual
    (queued : ∀ p∈demanded N L,p∈I.pivots)
    (cover : ∀ p∈I.pivots,∀ key,I.ledger.er (Sum.inr p) key≠0 → key∈I.ledger.base)
    (bindings : ∀ pe f W,(pe,f,W)∈ws → ∀ p,
      I.ledger.er (Sum.inr pe.1) (.prime p) =
        exponentVector ((W.map (correction (ids f))).flatten) (.prime p)) :
    ∃ (high : Finset I.Columns) (pivot : high→I.Rows),
      high.card=(demanded N L).length ∧
      (∀ p,∃ j : ℕ,I.rowID (pivot p)=Sum.inr j) ∧
      (∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0) := by
  exact indexed I (demanded N L) (unique N L) queued cover (fun p hp q hq=>
    original_bits I field fields book ids lead ret bindings p q hp hq)

end Actual
end RetainedPhysicalPivotIndex
set_option linter.hashCommand false in
#print axioms RetainedPhysicalPivotIndex.actual
